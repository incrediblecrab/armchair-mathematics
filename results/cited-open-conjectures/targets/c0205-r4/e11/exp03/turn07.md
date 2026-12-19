```python
from itertools import combinations
from threading import Timer
from time import monotonic
from hashlib import sha256
from pysat.card import CardEnc, ITotalizer
from pysat.formula import IDPool
from pysat.solvers import Solver

# Resolve the fixed-tier gap [14,15]. If an optional dispensable arc can
# be removed without creating a (3,3) vertex, remove it. This preserves
# every upper bound on misses: deleting arcs cannot create a bypass.
start = monotonic()
V = tuple(range(15))
L,R,T = V[:6],V[6:12],V[12:]
a,b,z = T
A = (1<<15)-1
private = [{3,4},{2,4,5},{0,3},{2},{1,5},{0,1,4}]
O,F = [],[]
for u in V:
    for v in V:
        if u==v or (u in L and v in R) or (u in R and v in L):
            continue
        if u in L and v in L:
            if v in private[u]: F.append((u,v))
        elif u in R and v in R:
            if u-6 in private[v-6]: F.append((u,v))
        elif not ((u==b and v in (1,4,5)) or (v==a and u in (7,10,11))):
            O.append((u,v))
E = O+F
idx = {e:i for i,e in enumerate(E)}
om = (1<<len(O))-1
def bits(m):
    while m:
        t = m & -m
        yield t.bit_length()-1
        m ^= t
def unions(side):
    r = [sum(1<<j for j,e in enumerate(E) if e[side]==i) for i in V]
    out = [0]*(A+1)
    for x in range(1,A+1):
        t = x & -x
        out[x] = out[x^t] | r[t.bit_length()-1]
    return out
row,col = unions(0),unions(1)
Z = set()
W = {e:set() for e in E}
for i,j in combinations(V,2):
    rest = A ^ (1<<i) ^ (1<<j)
    x = (rest-1)&rest
    while x:
        c = row[x] & col[rest^x]
        fixed = c & ~om
        if not fixed: Z.add(c)
        elif fixed&(fixed-1)==0: W[E[fixed.bit_length()-1]].add(c&om)
        x = (x-1)&rest
def minimal(xs,impossible=()):
    out = []
    for m in sorted(xs,key=lambda n:(n.bit_count(),n)):
        if not any((d&m)==d for d in impossible) and not any((d&m)==d for d in out):
            out.append(m)
    return out
Z = minimal(Z)
assert len(Z)==124
for e in F: W[e] = minimal(W[e],Z)
for c in Z:
    for j in bits(c): W[O[j]].add(c^(1<<j))

pool = IDPool(start_from=len(O)+1)
new = pool.id
cs = [[j+1 for j in bits(c)] for c in Z]
def atmost(xs,k,guard=()):
    if k>=len(xs): return
    if k<0:
        cs.append(list(guard))
    elif len(xs)<=8:
        cs.extend(list(guard)+[-l for l in t] for t in combinations(xs,k+1))
    else:
        cs.extend(list(guard)+c for c in CardEnc.atmost(xs,k,vpool=pool).clauses)
tight = {}
for i in V:
    pick = new()
    to,ti = tight[i,0],tight[i,1] = new(),new()
    cs.extend([[-to,pick],[-ti,-pick]])
    for side in range(2):
        ls = [j+1 for j,e in enumerate(O) if e[side]==i]
        f = sum(e[side]==i for e in F)
        atmost([-l for l in ls],len(ls)+f-3)
        atmost([-l for l in ls],len(ls)+f-4,[-pick if side==0 else pick])
        atmost(ls,4-f,[-tight[i,side]])
        atmost(ls,3-f,[-tight[i,1-side]])

# One literal per distinct set of optional arcs that must be absent.
wlit = {}
with Solver(name="m22",bootstrap_with=cs) as base:
    for m in sorted(set().union(*W.values())):
        neg = [-(j+1) for j in bits(m)]
        if not base.propagate(assumptions=neg)[0]:
            continue
        wlit[m] = w = new()
        cs.extend([[-w,l] for l in neg])
        cs.append([w]+[-l for l in neg])
bad = {}
for e in E:
    j = idx[e]
    d = bad[e] = new()
    ws = [wlit[m] for m in sorted(W[e]) if m in wlit]
    cs.append(([-(j+1)] if j<len(O) else [])+[d]+ws)
    for w in ws: cs.append([-d,-w])
    if j<len(O):
        u,v = e
        cs.extend([[-d,j+1],[-d,tight[u,0],tight[v,1]]])
        for w in ws: cs.append([-w,j+1])

def g(i):
    return i+6 if i<6 else i-6 if i<12 else {a:b,b:a,z:z}[i]
def mir(e): return g(e[1]),g(e[0])
assert set(map(mir,O))==set(O) and set(map(mir,F))==set(F)
group = [[e for e in E if e[0] in s or e[1] in s] for s in (L,R)]
group.append([e for e in E if e[0] in T and e[1] in T])
assert sum(map(len,group))==len(E)
rhs = []
top = pool.top
for es,cap in zip(group,(8,8,2)):
    with ITotalizer(lits=[bad[e] for e in es],ubound=cap,top_id=top) as c:
        rhs.append(list(c.rhs))
        cs.extend(c.cnf.clauses)
        top = c.top_id

# Lex leader for cases with equal caps on both bags. On each 2-cycle of
# the bag-swap/reversal, compare the lower-indexed edge with its mate.
sym = []
prefix = None
for j,e in enumerate(O):
    q = idx[mir(e)]+1
    p = j+1
    if p>=q: continue
    guard = [] if prefix is None else [-prefix]
    sym.append(guard+[-p,q])
    top += 1
    sym.extend([guard+[p,q,top],guard+[-p,-q,top]])
    prefix = top

def reach(rows,m,u):
    seen = todo = 1<<u
    while todo:
        t = todo & -todo
        todo ^= t
        q = rows[t.bit_length()-1] & m & ~seen
        todo |= q
        seen |= q
    return seen
ds = [sum(1<<i for i in s) for k in range(3) for s in combinations(V,k)]
def audit(pos,caps):
    es = F+[e for j,e in enumerate(O) if j+1 in pos]
    rows = [sum(1<<v for u,v in es if u==i) for i in V]
    rev = [sum(1<<u for u,v in es if v==i) for i in V]
    deg = [(f.bit_count(),r.bit_count()) for f,r in zip(rows,rev)]
    assert all(min(d)>=3 and max(d)>=4 for d in deg)
    for s in ds:
        m = A^s
        u = next(bits(m))
        assert reach(rows,m,u)==reach(rev,m,u)==m
    disp = set()
    for u,v in es:
        rows[u] ^= 1<<v
        if all(reach(rows,A^s,u)>>v&1 for s in ds if not s&((1<<u)|(1<<v))):
            disp.add((u,v))
        rows[u] ^= 1<<v
    counts = [len(disp.intersection(es)) for es in group]
    assert all(d is None or n<=d for n,d in zip(counts,caps))
    print("verified SAT: 121/121; counts",counts,"arcs",len(es),"rows",rows,
          "dispensable",sorted(disp),flush=True)
    return len(disp)

def query(caps,seconds):
    formula = cs+([*sym] if caps[0]==caps[1] else [])
    formula += [[-r[d]] for r,d in zip(rhs,caps) if d is not None]
    with Solver(name="g4",bootstrap_with=formula,with_proof=True) as s:
        tm = Timer(seconds,s.interrupt); tm.start()
        try: ok = s.solve_limited(expect_interrupt=True)
        finally: tm.cancel(); tm.join()
        print("caps",caps,"SAT?",ok,"conflicts",s.accum_stats()["conflicts"],
              "elapsed",round(monotonic()-start,1),flush=True)
        if ok is True:
            return ("sat",audit(set(s.get_model()),caps))
        if ok is None: return ("unknown",None)
        pf = s.get_proof() or []
    digest = sha256()
    n = 0
    with Solver(name="m22",bootstrap_with=formula) as p:
        empty = False
        for line in pf:
            if line.startswith("d "): continue
            c = list(map(int,line.split()))
            assert c.pop()==0
            assert not p.propagate(assumptions=[-l for l in c])[0]
            p.add_clause(c)
            digest.update((" ".join(map(str,c+[0]))+"\n").encode())
            n += 1
            if not c: empty = True; break
            if n%10000==0 and monotonic()-start>277:
                print("proof replay unfinished",caps,n,flush=True)
                return ("UNSAT-unreplayed",None)
        if not empty:
            assert not p.propagate()[0]
            digest.update(b"0\n"); n += 1
    print("checked",caps,"RUP additions",n,"sha256",digest.hexdigest(),flush=True)
    return ("checked",n)

# Up to exchanging bags, these cases cover every total <=14:
# either the smaller bag has <=5, or both have >=6, leaving <=2 slack.
cases = [(5,None,None),(6,6,2),(6,7,1),(7,7,0),(6,8,0)]
results = {}
print("absent-mask literals",len(wlit),"clauses",len(cs),flush=True)
found = False
for limit in (18,44,75):
    for caps in cases:
        if results.get(caps,("unknown",))[0]!="unknown": continue
        left = 255-(monotonic()-start)
        if left<1: break
        results[caps] = query(caps,min(left,limit))
        if results[caps][0]=="sat" and results[caps][1]<=14:
            found = True; break
    if found or monotonic()-start>254: break
print("fixed gap results",results,flush=True)
if all(results.get(c,("",))[0]=="checked" for c in cases):
    print("EXACT fixed minimum 15, using the previously audited 15-miss graph",flush=True)
elif found:
    print("EXACT fixed minimum 14, using the previously checked lower bound",flush=True)
```
