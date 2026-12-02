```python
from itertools import combinations
from hashlib import sha256
from threading import Timer
from time import monotonic
from pysat.solvers import Glucose4, Minisat22

seed = (394,457,56,387,97,22,52,84,100)
O, W, V = range(9), range(9,15), range(15)
E = [(u,v) for u in O for v in O if seed[u] & (1<<v)]
A = E + [(u,w) for u in O for w in W] + [(w,v) for w in W for v in O]
idx = {e:i+1 for i,e in enumerate(A)}
old, new, full = 511, 63<<9, (1<<15)-1

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def reach(g,u,live):
    seen = todo = 1<<u
    while todo:
        b = todo & -todo
        z = g[b.bit_length()-1] & live & ~seen
        todo = (todo^b) | z
        seen |= z
    return seen

def rev(g):
    return [sum(1<<u for u,row in enumerate(g) if row & (1<<v))
            for v in range(len(g))]

def dels(n):
    return [sum(1<<i for i in s) for k in range(3) for s in combinations(range(n),k)]

def strong(g,s):
    live = ((1<<len(g))-1)^s
    u = next(bits(live))
    return reach(g,u,live)==live and reach(rev(g),u,live)==live

assert all(strong(seed,s) for s in dels(9))
D15 = dels(15)

# Enumerate actual (L,S,R) cuts, rather than asking SAT to assign their sides.
# A failing cut can be padded to |S|=2 while preserving two unreachable endpoints.
# Both sides contain old vertices: every new vertex has three old neighbors
# in each direction and at most two can be deleted.
cuts = []
for sp in combinations(V,2):
    s = sum(1<<i for i in sp)
    t = (s & new).bit_count()
    if not t:
        continue
    available = old & ~s
    lo = available
    while lo:
        ro = available ^ lo
        cross = [(u,v) for u,v in E if lo>>u&1 and ro>>v&1]
        # Each crossing seed arc must use one of the t deleted routers.
        if (ro and len(cross)<=3*t and
            all(sum(a==u for a,b in cross)<=t for u in O) and
            all(sum(b==v for a,b in cross)<=t for v in O)):
            wn = new & ~s
            ln = wn
            while True:
                rn = wn ^ ln
                if ((not ln or ((lo|s)&old).bit_count()>=3) and
                    (not rn or ((ro|s)&old).bit_count()>=3)):
                    l,r = lo|ln,ro|rn
                    crossing = sum(1<<(idx[u,v]-1) for u,v in A if l>>u&1 and r>>v&1)
                    cuts.append((l,r,crossing))
                if not ln:
                    break
                ln = (ln-1)&wn
        lo = (lo-1)&available

def minimal_masks(masks):
    keep = []
    for m in sorted(set(masks),key=lambda x:(x.bit_count(),x)):
        if not any(k&m==k for k in keep):
            keep.append(m)
    return keep

def formula(P):
    cnf = []
    nv = len(A)
    def fresh():
        nonlocal nv
        nv += 1
        return nv
    def amo(xs):
        cnf.extend([[-x,-y] for x,y in combinations(xs,2)])
    x = {(e,w):fresh() for e in E for w in W}
    for e in E:
        opts = [idx[e]]+[x[e,w] for w in W]
        cnf.append(opts)
        amo(opts)
    for w in W:
        for i in O:
            for j,leg in [(0,(i,w)),(1,(w,i))]:
                xs = [x[e,w] for e in E if e[j]==i]
                amo(xs)
                cnf.append([-idx[leg]]+xs)
                cnf.extend([[-p,idx[leg]] for p in xs])
        into = [idx[u,w] for u in O]
        cnf.extend([[-a for a in c] for c in combinations(into,4)])
        cnf.extend([list(c) for c in combinations(into,7)])
    for e in P:
        if e in idx:
            cnf.append([-idx[e]])
    groups = [[] for _ in range(5)]
    for l,r,mask in cuts:
        repairs = [i for i,(u,v) in enumerate(P) if l>>u&1 and r>>v&1]
        if len(repairs)<=1:
            groups[1+repairs[0] if repairs else 0].append(mask)
    groups = [minimal_masks(g) for g in groups]
    # No crossing repair: the base must cross. Exactly one: the base must
    # fail to cross at least one such cut for that repair to be critical.
    for mask in groups[0]:
        cnf.append([i+1 for i in bits(mask)])
    acts = []
    for group in groups[1:]:
        act = fresh()
        acts.append(act)
        ws = []
        for mask in group:
            y = fresh()
            ws.append(y)
            cnf.extend([[-y,-(i+1)] for i in bits(mask)])
        cnf.append([-act]+ws)
    return cnf,x,acts,list(map(len,groups))

def limited(sol,seconds,assumptions=()):
    timer = Timer(seconds,sol.interrupt)
    timer.start()
    try:
        return sol.solve_limited(assumptions=list(assumptions),expect_interrupt=True)
    finally:
        timer.cancel()
        timer.join()
        sol.clear_interrupt()

def check_rup(cnf,proof):
    # Independent engine, propagation only. Ignoring deletions is sound.
    added = 0
    with Minisat22(bootstrap_with=cnf) as ck:
        for line in proof:
            if line.startswith('d'):
                continue
            row = [int(i) for i in line.split()]
            assert row[-1]==0
            c = row[:-1]
            ok,_ = ck.propagate(assumptions=[-i for i in c])
            if ok:
                return ("unverified",added,c[:8])
            added += 1
            if not c:
                return ("verified empty",added)
            ck.add_clause(c)
    return ("no empty",added)

def inspect(x,P,model):
    m = {i for i in model if i>0}
    triples = [tuple(e for e in E if x[e,w] in m) for w in W]
    g = list(seed)+[0]*6
    for w,T in zip(W,triples):
        assert len(T)==len(set(u for u,v in T))==len(set(v for u,v in T))==3
        for u,v in T:
            assert g[u]>>v&1
            g[u] ^= 1<<v
            g[u] |= 1<<w
            g[w] |= 1<<v
    for u,v in P:
        assert not g[u]>>v&1
        g[u] |= 1<<v
    assert sum(row.bit_count() for row in g)==53
    assert all(strong(g,s) for s in D15)
    rg = rev(g)
    assert all((g[i].bit_count(),rg[i].bit_count())!=(3,3) for i in V)
    seps = {}
    for u in V:
        for v in bits(g[u]):
            h = g.copy()
            h[u] ^= 1<<v
            seps[u,v] = next((tuple(bits(s)) for s in D15
                              if not s & ((1<<u)|(1<<v)) and
                              not reach(h,u,full^s)>>v&1),None)
    repair_seps = [seps[e] for e in P]
    removable = [e for e,z in seps.items() if z is None]
    return (sum(z is not None for z in repair_seps),-len(removable)),dict(
        masks=g,triples=triples,repairs=P,repair_separators=repair_seps,
        removable=removable,all_separators=seps if not removable else None)

patterns = [[e,(9,10),(11,12),(13,14)] for e in [(7,8),(8,7)]]
patterns += [[e,f,(11,12),(13,14)] for e in [(7,9),(9,7)] for f in [(8,10),(10,8)]]
best = (-1,-1000)
example = None
print("actual cut partitions retained:",len(cuts),flush=True)
for P in patterns:
    c,x,acts,sizes = formula(P)
    all4 = c+[[a] for a in acts]
    t = monotonic()
    with Glucose4(bootstrap_with=all4,with_proof=True) as sol:
        ok = limited(sol,18)
        if ok is False:
            proof = sol.get_proof()
            print(P,"minimal cut-clause counts",sizes,"clauses",len(all4),
                  "4-critical: UNSAT",check_rup(all4,proof),
                  "proof SHA256",sha256('\n'.join(proof).encode()).hexdigest(),
                  "sec",round(monotonic()-t,2),flush=True)
        elif ok is True:
            score,ex = inspect(x,P,sol.get_model())
            print("4-critical model",score,ex,flush=True)
            if score>best:
                best,example = score,ex
            continue
        else:
            print(P,"4-critical timeout",flush=True)
    # Determine the best possible number of critical repairs, not just a
    # sampled lower bound. Stop at the first witness at a given cardinality.
    budget = monotonic()+19
    unknown = []
    found = False
    with Minisat22(bootstrap_with=c) as sol:
        for k in (3,2,1,0):
            for sub in combinations(acts,k):
                remaining = budget-monotonic()
                if remaining<=0:
                    unknown.append(k)
                    break
                ok = limited(sol,min(3,remaining),sub)
                if ok is None:
                    unknown.append(k)
                if ok is True:
                    score,ex = inspect(x,P,sol.get_model())
                    assert score[0]>=k
                    print(P,"critical repairs attained",score[0],
                          "unresolved above this level",[j for j in unknown if j>score[0]],
                          "total removable in witness",-score[1],flush=True)
                    if score>best:
                        best,example = score,ex
                    found = True
                    break
            if found:
                break
    if not found:
        print(P,"no partial witness within budget; unresolved",unknown,flush=True)
print("best explicit completion (not claimed minimal unless removable is empty):",example)
```
