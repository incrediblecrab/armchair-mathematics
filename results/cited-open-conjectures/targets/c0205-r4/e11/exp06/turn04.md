```python
from itertools import combinations
from collections import Counter, defaultdict
from time import monotonic
from pysat.solvers import Solver
from pysat.formula import IDPool

# Independent order-16 check: no forest bound and no restriction on
# permutation cycle lengths. Generate cuts directly from vertex deletions.
n = 16
V = range(n)
F = (1 << n)-1
B = {(u,(u+d)%n) for u in V for d in (-1,1)}
E = sorted((u,v) for u in V for v in V if u != v and (u,v) not in B)
def bits(x):
    while x:
        b = x & -x
        yield b.bit_length()-1
        x ^= b
def rot(x,d):
    return ((x<<d)|(x>>(n-d))) & F

zero, single = [], defaultdict(list)
for a,b in combinations(V,2):
    alive = F ^ (1<<a) ^ (1<<b)
    x = (alive-1)&alive
    while x:
        y = alive^x
        pos,neg = rot(x,1)&y, rot(x,n-1)&y
        h = pos.bit_count()+neg.bit_count()
        if h==0:
            zero.append((x,y))
        elif h==1 and min(x.bit_count(),y.bit_count()) >= 2:
            v = (pos|neg).bit_length()-1
            u = (v+(-1 if pos else 1))%n
            single[u,v].append((x,y))
        x = (x-1)&alive
assert len(zero)==208 and set(single)==B
print("Direct cut enumeration: zero cycle crossings",len(zero),
      "one cycle crossing with nonsingleton shores per cycle arc",
      sorted(Counter(map(len,single.values())).items()),flush=True)

masks = {}
for tail in combinations(V,8):
    t = sum(1<<u for u in tail)
    if t in masks: continue
    r = sum(1<<((-u)%n) for u in tail)
    for x in (t,r,F^t,F^r):
        for d in V:
            masks[rot(x,d)] = t
weights = Counter(masks.values())
assert sum(weights.values())==12870
def heavy_cycle(t):
    return sorted((u,v) for u,v in B if t>>u&1 and not (t>>v&1))

def clauses(T):
    H = F^T
    pool = IDPool()
    C = []
    p = {e:pool.id(('p',e)) for e in E}
    m = {e:pool.id(('m',e)) for e in E if T>>e[0]&1 and H>>e[1]&1}
    def one(ls):
        C.append(ls)
        C.extend([-a,-b] for a,b in combinations(ls,2))
    for u in V:
        one([v for (i,j),v in p.items() if i==u])
        one([v for (i,j),v in p.items() if j==u])
        one([v for e,v in m.items() if u in e])
    for e in m:
        C.append([-m[e],-p[e]])
    tab = {}
    def row(xs):
        if not xs: return 0
        if len(xs)==1: return xs[0]
        if xs not in tab:
            g = tab[xs] = pool.id()
            C.extend([-i,g] for i in xs)
            C.append([-g,*xs])
        return tab[xs]
    def cross(x,y):
        return [r for u in bits(x) for D in (p,m)
                if (r:=row(tuple(D[u,v] for v in bits(y) if (u,v) in D)))]
    only = defaultdict(list)
    for x,y in zero:
        rr = cross(x,y)
        C.append(rr)
        if min(x.bit_count(),y.bit_count())<2: continue
        if (x&T).bit_count()+(y&H).bit_count()>9: continue
        es = [e for e in m if x>>e[0]&1 and y>>e[1]&1]
        if not es: continue
        w = pool.id()
        # Each p-row and each m-row contributes at most one selected arc.
        C.extend([-w,-i,-j] for i,j in combinations(rr,2))
        for e in es: only[e].append(w)
    require_p = pool.id()
    for e in m:
        C.append([-m[e],*only[e]])
        C.append([-require_p,-p[e],*only[e]])
    for e in heavy_cycle(T):
        ws = []
        for x,y in single[e]:
            if (x&T).bit_count()+(y&H).bit_count()>8: continue
            w = pool.id()
            ws.append(w)
            C.extend([-w,-r] for r in cross(x,y))
        C.append(ws)
    return C,p,m,require_p

def replay(P,M):
    A = B | set(enumerate(P)) | set(M)
    assert len(A)==56
    D = [sum(1<<j for i,j in A if i==u) for u in V]
    R = [sum(1<<i for i,j in A if j==u) for u in V]
    def reach(G,u,L):
        seen = front = 1<<u
        while front:
            nxt = 0
            for v in bits(front): nxt |= G[v]
            front = nxt & L & ~seen
            seen |= front
        return seen
    dels = [(s,F^sum(1<<u for u in s)) for h in range(3) for s in combinations(V,h)]
    for s,L in dels:
        u = next(bits(L))
        assert reach(D,u,L)==reach(R,u,L)==L
    cert = {}
    for u,v in sorted(A):
        D[u] ^= 1<<v
        for s,L in dels:
            if u not in s and v not in s and not (reach(D,u,L)>>v&1):
                cert[u,v]=s
                break
        D[u] ^= 1<<v
    degrees = [(R[u].bit_count(),D[u].bit_count()) for u in V]
    assert set(degrees)=={(3,4),(4,3)}
    assert set(M)|{e for e in B if degrees[e[0]][1]==degrees[e[1]][0]==4} <= cert.keys()
    return len(dels),degrees,cert,sorted(A-cert.keys())

start = monotonic()
results = defaultdict(Counter)
todo = defaultdict(list)
first_sat = None
# The weaker query omits every permutation-chord criticality constraint.
# If it is UNSAT, both queries are settled by that one solve.
for T,wt in sorted(weights.items(),key=lambda z:(len(heavy_cycle(z[0])),z[0])):
    h = len(heavy_cycle(T))
    if monotonic()-start>248:
        todo[h].append(hex(T))
        continue
    C,p,m,w = clauses(T)
    with Solver(name='cadical195',bootstrap_with=C) as sol:
        sol.conf_budget(18000)
        weak = sol.solve_limited(assumptions=[-w])
        full = False
        if weak is not False:
            if weak is True and first_sat is None:
                model = set(sol.get_model())
                P = [next(j for (i,j),k in p.items() if i==u and k in model) for u in V]
                M = sorted(e for e,k in m.items() if k in model)
                passed,degs,cert,missing = replay(P,M)
                first_sat = (hex(T),P,M,passed,missing)
                print("first matching+cycle survivor",first_sat,flush=True)
            sol.conf_budget(35000)
            full = sol.solve_limited(assumptions=[w])
            if full is True:
                model = set(sol.get_model())
                P = [next(j for (i,j),k in p.items() if i==u and k in model) for u in V]
                M = sorted(e for e,k in m.items() if k in model)
                passed,degs,cert,missing = replay(P,M)
                assert not missing
                print("CANDIDATE",P,M,degs,passed,sorted(cert.items()),flush=True)
        results[h][str(weak),str(full)] += 1
        if full is None: todo[h].append(hex(T))
    if sum(results[h].values())==sum(len(heavy_cycle(U))==h for U in weights):
        print("heavy cycle arcs",h,"(weak,full):",dict(results[h]),
              "elapsed",round(monotonic()-start,1),flush=True)
print("remaining full-query masks",dict(todo),"elapsed",round(monotonic()-start,1),flush=True)
```
