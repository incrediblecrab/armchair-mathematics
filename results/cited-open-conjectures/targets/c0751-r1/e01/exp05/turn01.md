```python
from itertools import product, combinations
from collections import Counter, defaultdict
from functools import reduce
from math import gcd
from random import Random
from time import monotonic
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool

k = 10
V = [v for v in product((-1, 0, 1), repeat=3) if any(v)]
rng = Random(260078)
axes = [(1,0,0), (0,1,0), (0,0,1)]
counts = Counter()
for trial in range(5000):
    # Plant a common hole on each positive coordinate face; allow all
    # other holes, including those on opposite rays, to vary independently.
    planted = rng.sample(range(k), 3)
    H = {}
    for v in V:
        forced = {planted[i] for i in range(3) if v[i] == 1}
        H[v] = forced | set(rng.sample(sorted(set(range(k))-forced), 3-len(forced)))
    axis_m = tuple(21-sum(len(set.intersection(*(H[v] for v in V if v[i]==s)))
                               for s in (-1, 1)) for i in range(3))
    if trial < 5:
        S = [tuple(x << t for x in v) for v in V for t in range(k) if t not in H[v]]
        assert len(S) == 182 and axis_m == tuple(len({p[i] for p in S}) for i in range(3))
    if any(n % 2 for n in axis_m):
        counts["fail coordinate screen"] += 1
        continue
    m = len({(v[0]+v[1]) << t for v in V for t in range(k) if t not in H[v]})
    counts["pass coordinates; m(1,1,0)="+str(m)] += 1
print("Planted coordinate-screen trials:", sorted(counts.items()), flush=True)

# Necessary condition for the ENTIRE 3D family: on projecting away z,
# the origin survives and each of the eight 2D rays has at most three holes
# (the intersection of three 3D hole sets). Relax all other couplings.
R = [r for r in product((-1,0,1), repeat=2) if any(r)]
P = [(0,0)] + [(x << t,y << t) for x,y in R for t in range(k)]
N = len(P)
def normal(p,q):
    a,b = p[1]-q[1],q[0]-p[0]
    g = gcd(a,b)
    if a<0 or (a==0 and b<0): g=-g
    return (a//g,b//g)
U = sorted({normal(p,q) for p,q in combinations(P,2)})
U = [(1,1 << 14)] + U
rows = []
for a,b in U:
    levels = defaultdict(list)
    for i,(x,y) in enumerate(P):
        levels[a*x+b*y].append(i)
    assert len(levels) % 2 == 1
    # Full projection is symmetric and contains zero. Its cardinality is
    # odd, so an odd number of its levels must disappear. Zero cannot.
    rows.append([tuple(ids) for t,ids in levels.items() if t])
assert len(rows[0]) == 80
print("Relaxed planar screen: points, directions incl. generic:", N,len(U), flush=True)

pool = IDPool(start_from=N)
cnf = []
for i in range(8):
    cnf.extend(CardEnc.atmost(list(range(1+i*k,1+(i+1)*k)), 3, vpool=pool,
                             encoding=EncType.seqcounter).clauses)
def xor_gate(a,b):
    c = pool.id()
    cnf.extend([[-a,-b,-c], [a,b,-c], [a,-b,c], [-a,b,c]])
    return c
def missing(m):
    if len(m)==1: return m[0]
    z=pool.id(('monomial',m))
    if z not in defined:
        defined.add(z)
        cnf.extend([[-z,i] for i in m])
        cnf.append([z]+[-i for i in m])
    return z
defined=set()
opp = {i:P.index((-x,-y)) for i,(x,y) in enumerate(P)}
pair_vars={}
def asym(m):
    nm=tuple(sorted(opp[i] for i in m))
    key=tuple(sorted((m,nm)))
    if key not in pair_vars:
        pair_vars[key]=xor_gate(missing(key[0]),missing(key[1]))
    return pair_vars[key]
eqs=[]
for row in rows:
    ids={asym(m) for m in row}
    assert 2*len(ids)==len(row)
    eqs.append((ids,1))
gen=eqs[0][0]
eqs=[eqs[0]]+[(ids^gen,0) if len(ids^gen)<len(ids) else (ids,1)
                for ids,_ in eqs[1:]]
basis={}
inconsistent=False
for ids,rhs in sorted(eqs,key=lambda e:len(e[0])):
    ids=set(ids)
    while ids:
        p=max(ids)
        if p not in basis:
            basis[p]=(ids,rhs)
            break
        other,c=basis[p]
        ids=ids^other
        rhs^=c
    else:
        if rhs: inconsistent=True; break
print("Conjugate-monomial linear relaxation: variables, rank, inconsistent:",
      len(pair_vars),len(basis),inconsistent,flush=True)
if not inconsistent:
    from threading import Timer
    for ids,rhs in eqs:
        if not ids:
            if rhs: cnf.append([])
            continue
        xs=sorted(ids)
        z=reduce(xor_gate,xs)
        cnf.append([z if rhs else -z])
    print("SAT variables, clauses:",pool.top,len(cnf),flush=True)
    with Solver(name='cadical195',bootstrap_with=cnf) as sol:
        sol.conf_budget(180000)
        t0=monotonic()
        result=sol.solve_limited()
        print("SAT result (None = budget exhausted):",result,
              "conflicts:",sol.accum_stats().get("conflicts"),
              "seconds:",round(monotonic()-t0,2),flush=True)
        if result is True:
            pos={i for i in sol.get_model() if i>0}
            T=[p for i,p in enumerate(P) if i==0 or i not in pos]
            assert all(len({a*x+b*y for x,y in T})%2==0 for a,b in U)
            print("Projected survivor only; holes in lexicographic 2D ray order:",
                  [[t for t in range(k) if 1+j*k+t in pos] for j in range(8)])
```
