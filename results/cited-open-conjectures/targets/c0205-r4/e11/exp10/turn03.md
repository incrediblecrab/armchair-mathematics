```python
from itertools import combinations
from collections import Counter, defaultdict
from time import monotonic
from pysat.solvers import Solver
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType

base = (356,712,1283,534,108,89,51,12803,9733,3210,6420,13352,10448,6560)
E = [(u,v) for u,m in enumerate(base) for v in range(14) if m>>v&1]
R = {u for u,m in enumerate(base) if m.bit_count()>4}
C = {v for v in range(14) if sum(m>>v&1 for m in base)>4}
H = [e for e in E if e[0] in R and e[1] in C]
out = [[e for e in E if e[0]==u] for u in range(14)]
priority = [(10,4),(7,0),(7,1),(8,0),(8,2),(9,1),(10,2),
            (12,4),(11,5),(13,5),(9,3),(11,3),(12,6)]
assert set(priority)==set(H)
FULL = (1<<28)-1

def reach(a,root,keep):
    got = todo = 1<<root
    while todo:
        b = todo & -todo
        new = a[b.bit_length()-1] & keep & ~got
        todo = (todo^b)|new
        got |= new
    return got

def check(a):
    rev = [sum((m>>v&1)<<u for u,m in enumerate(a)) for v in range(28)]
    count = 0
    for d in range(4):
        for S in combinations(range(28),d):
            keep = FULL ^ sum(1<<v for v in S)
            root = (keep&-keep).bit_length()-1
            count += 1
            x = reach(a,root,keep)
            if x!=keep: return count,(x,S,keep^x)
            y = reach(rev,root,keep)
            if y!=keep: return count,(keep^y,S,y)
    assert count==3683
    return count,None

def layer(u,w):
    # Relabel sheets away from the switched tails to normalize a forest
    # rooted there. This does not move either selected sheet-zero tail.
    par = list(range(14))
    def root(v):
        while v!=par[v]:
            v = par[v]
        return v
    if u>=0: par[w] = u
    zero = set()
    for e in priority:
        x,y = map(root,e)
        if x!=y:
            zero.add(e)
            par[y] = x
    assert len(zero)==(12 if u>=0 else 13)
    pool = IDPool()
    sign = {e:pool.id() for e in E if e not in zero}
    f = Solver(name="cadical195")
    select = {}
    if u>=0:
        for t in (u,w):
            opts = [pool.id() for e in out[t]]
            select.update(zip(out[t],opts))
            f.add_clause(opts)
            for x,y in combinations(opts,2): f.add_clause([-x,-y])

    conj = {}
    def both(x,y):
        if not x or not y: return x or y
        key = tuple(sorted((x,y)))
        if key not in conj:
            p = conj[key] = pool.id()
            f.append_formula([[-p,x],[-p,y],[p,-x,-y]])
        return conj[key]
    slots, tags = [],[]
    occupy = defaultdict(list)
    for e in E:
        t,h = e
        j = sign.get(e,0)
        for s in (0,1):
            tails = [(t+14*s,0)]
            if not s and e in select:
                tails = [(t,-select[e]),(w if t==u else u,select[e])]
            heads = [(h+14*s,-j),(h+14*(1-s),j)] if j else [(h+14*s,0)]
            alts = []
            for T,x in tails:
                for A,y in heads:
                    p = both(x,y)
                    alts.append((T,A,p))
                    if T==A: f.add_clause([-p] if p else [])
                    for q,idx in occupy[T,A]:
                        if idx!=len(slots):
                            f.add_clause([-v for v in (p,q) if v])
                    occupy[T,A].append((p,len(slots)))
            slots.append(alts)
            tags.append((e,s))

    def heavy(t,h): return t%14 in R and h%14 in C
    tests = [i for i,alts in enumerate(slots) if any(heavy(t,h) for t,h,_ in alts)]
    tests.sort(key=lambda i:(priority.index(tags[i][0]) if tags[i][0] in H else 13,
                             -tags[i][1],tags[i][0]))
    witness = {}
    def add(i):
        L = [pool.id() for _ in range(28)]
        S = [pool.id() for _ in range(28)]
        witness[i]=S
        f.append_formula(CardEnc.atmost(S,3,vpool=pool,encoding=EncType.seqcounter).clauses)
        f.append_formula([[-x,-z] for x,z in zip(L,S)])
        for k,alts in enumerate(slots):
            for t,h,p in alts:
                guard = [-p] if p else []
                if k!=i:
                    f.add_clause(guard+[-L[t],L[h],S[h]])
                elif heavy(t,h):
                    for lit in (L[t],-L[h],-S[h]): f.add_clause(guard+[lit])

    def solve(n):
        f.conf_budget(n)
        return f.solve_limited()
    ce = 0
    try:
        for pos,i in enumerate(tests,1):
            add(i)
            if pos not in (2,6,12,18,24,len(tests)): continue
            res = solve(2500 if pos<len(tests) else 24000)
            if res is False: return "excluded",pos,ce
        while res is True:
            model = set(f.get_model())
            bits = sum(1<<j for j,e in enumerate(E) if sign.get(e,0) in model)
            a,b = (next(e for e in out[t] if select[e] in model) for t in (u,w)) if u>=0 else (None,None)
            adj = [0]*28
            edges = []
            for i,(e,s) in enumerate(tags):
                t,h = e
                T = ((b[0] if e==a else a[0] if e==b else t) if not s else t+14)
                A = h+14*(s^(bits>>E.index(e)&1))
                assert [(v,z) for v,z,p in slots[i] if not p or p in model]==[(T,A)]
                assert T!=A and not adj[T]>>A&1
                adj[T] |= 1<<A
                edges.append((T,A))
            cuts = []
            for i,(t,h) in enumerate(edges):
                if not heavy(t,h): continue
                S = tuple(v for v,p in enumerate(witness[i]) if p in model)
                row = adj.copy()
                row[t] ^= 1<<h
                keep = FULL^sum(1<<v for v in S)
                assert len(S)<=3 and t not in S and h not in S and not reach(row,t,keep)>>h&1
                cuts.append((t,h,S))
            n,fail = check(adj)
            if fail is None:
                deg = [(m.bit_count(),sum(q>>v&1 for q in adj)) for v,m in enumerate(adj)]
                assert all(min(d)>=4 and d!=(4,4) for d in deg)
                assert {(t,h) for t,h,S in cuts}=={(t,h) for t,h in edges if deg[t][0]>4 and deg[h][1]>4}
                print("CANDIDATE lex E bits",bits,"switch",a,b,"masks",adj,
                      "heavy cuts",cuts,"connectivity passes",n,"degree histogram",Counter(deg),flush=True)
                return "candidate",pos,ce
            X,S,Y = fail
            crossing = {p for alts in slots for t,h,p in alts if X>>t&1 and Y>>h&1}
            assert 0 not in crossing and not crossing&model
            f.add_clause(list(crossing))
            ce += 1
            if monotonic()-start>235: return "unknown",pos,ce
            res = solve(24000)
        return ("excluded" if res is False else "unknown"),pos,ce
    finally:
        f.delete()

start = monotonic()
groups = [(-1,-1),(0,5)]+sorted((g for g in combinations(range(14),2) if g!=(0,5)),
    key=lambda g:(not ((g[0] in R)^(g[1] in R)),g))
print("Unrestricted signs:",len(E),"base arcs;",2**len(E),"assignments per switch before gauge",flush=True)
status = {}
prefix = Counter()
for u,w in groups:
    result,p,ce = layer(u,w)
    status[u,w] = result
    if result=="excluded": prefix[p]+=1
    if len(status)<=4 or len(status)%8==0 or result=="candidate":
        print("group",len(status),(u,w),result,p,ce,"cumulative",dict(Counter(status.values())),
              "seconds",round(monotonic()-start,1),flush=True)
    if result=="candidate" or monotonic()-start>231: break
excluded = {g for g,r in status.items() if r=="excluded"}
print("unresolved groups in processed order:",[g for g in status if status[g]=="unknown"])
print("unprocessed groups:",[g for g in groups if g not in status])
print("UNSAT prefix lengths:",sorted(prefix.items()))
mix = Counter()
for u,w in excluded:
    for a,b in ([(a,b) for a in out[u] for b in out[w]] if u>=0 else [(None,None)]):
        h = 2*len(H)
        if a is not None:
            h += int(a[0] in R and b[1] in C)+int(b[0] in R and a[1] in C)-int(a in H)-int(b in H)
        mix[h]+=1
print("unrestricted-sign switch choices excluded, before simplicity restriction, by heavy count:",sorted(mix.items()))
```
