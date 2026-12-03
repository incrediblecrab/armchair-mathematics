```python
from itertools import combinations, product, combinations_with_replacement
from collections import Counter, defaultdict
from math import prod, factorial
from time import monotonic
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

# Split each capacity as 3*T+r. Select whole triples and residual edges
# independently. Success gives an actual factor; failure is inconclusive,
# because a factor is also allowed to break triples.
E = list(combinations(range(6), 2))
lowcap = [i >= 3 for i,j in E]
def coeff(n):
    a = [1]
    for _ in range(n):
        a = [sum(a[max(0,j-2):j+1]) for j in range(len(a)+2)]
    return a
ways3, ways15 = coeff(3), coeff(15)

# Enumerate ALL residual factors x in {0,1,2}^15 with degrees zero mod 3.
# Nine free edges of K5; edge 01 enforces sum(K5)=0 mod 3; edges to
# vertex 5 then enforce the other five equations.
I = [i for i,(a,b) in enumerate(E) if b != 5 and (a,b) != (0,1)]
stars = [E.index((a,5)) for a in range(5)]
seeds = defaultdict(list)
for z in product(range(3), repeat=9):
    x = [0]*15
    for i,n in zip(I,z):
        x[i] = n
    x[0] = -sum(z)%3
    d = [0]*6
    for (a,b),n in zip(E,x):
        d[a] += n
        d[b] += n
    for a,i in enumerate(stars):
        n = -d[a]%3
        x[i] = n
        d[a] += n
        d[5] += n
    assert all(t%3 == 0 for t in d) and sum(x)%3 == 0
    sig = (12-sum(x)//3,) + tuple((-t//3)%3 for t in d[:3])
    seeds[sig].append(tuple(x))
assert sum(map(len,seeds.values())) == 3**9

# A signature selector forbids every residual capacity dominating one of
# its seeds. SAT therefore supplies a residual table missed by this test;
# UNSAT eliminates the entire class, with no sampling of capacities.
selectors = {s:31+i for i,s in enumerate(sorted(seeds))}
S = Solver(name='g4')
for i in range(15):
    S.add_clause([-(2*i+2), 2*i+1])
for s,xs in seeds.items():
    for x in xs:
        S.add_clause([-selectors[s]] +
                     [-(2*i+n) for i,n in enumerate(x) if n])
top = max(selectors.values())
length = {}
for r in range(2,31,3):
    enc = CardEnc.atleast(list(range(1,31)), bound=r, top_id=top,
                          encoding=EncType.totalizer)
    top = enc.nv + 1
    length[r] = top
    for clause in enc.clauses:
        S.add_clause([-top] + clause)

# T has only six effective coordinates for whole triples: u_i counts the
# triples on the high-high edge opposite i; c_i counts triples from i to
# the three low vertices. Keep the exact number of labelled tables.
data = []
for p in combinations_with_replacement(list(product(range(3),range(7))), 3):
    u,c = zip(*p)
    t = sum(u)+sum(c)
    r = 64-3*t
    if not 0 <= r <= 30:
        continue
    orbit = 6//prod(factorial(n) for n in Counter(p).values())
    w = orbit * prod(ways3[n] for n in c) * ways15[r]
    sigs = set()
    for a in product(*(range(n+1) for n in u)):
        h = sum(a)
        for b in product(*(range(n+1) for n in c)):
            k = h+sum(b)
            if k <= 12:
                sigs.add((k, *((h-a[i]+b[i])%3 for i in range(3))))
    data.append((p,t,r,w,sigs.intersection(seeds)))
total = sum(v[3] for v in data)
# Independent count in original, uncompressed edge coordinates.
poly = [1]
for small in lowcap:
    cap = 2 if small else 8
    poly = [sum(poly[max(0,j-cap):j+1]) for j in range(len(poly)+cap)]
assert total == poly[64]
print("all labelled tables", total, "triple classes", len(data),
      "residual signatures", len(seeds), flush=True)

start = monotonic()
stats = defaultdict(Counter)
classes = Counter()
misses = []
empty = (12,0,0,0)
for p,t,r,w,sigs in sorted(data,key=lambda d:(d[2],d[0]),reverse=True):
    if empty in sigs:
        outcome = "triples"
    elif monotonic()-start > 150:
        outcome = "not-tested"
    else:
        assumptions = [length[r]] + [selectors[s] for s in sorted(sigs)]
        S.conf_budget(18000)
        ans = S.solve_limited(assumptions=assumptions)
        if ans is False:
            outcome = "triples+residual"
        elif ans is None:
            outcome = "budget"
        else:
            outcome = "class-has-miss"
            model = set(S.get_model())
            rv = tuple(int(2*i+1 in model)+int(2*i+2 in model)
                       for i in range(15))
            rv = list(rv)
            for i in range(15):
                n = min(rv[i],sum(rv)-r)
                rv[i] -= n
            assert sum(rv)==r
            if len(misses)<4:
                misses.append((p,r,tuple(rv)))
    stats[t][outcome] += w
    classes[outcome] += 1
S.delete()
print("class counts",dict(classes))
for t in sorted(stats):
    print("triple count",t,"labelled table weights",dict(stats[t]))
print("provably covered",sum(s['triples']+s['triples+residual'] for s in stats.values()),
      "out of",total)
print("first missed restricted-test examples (paired (u_i,c_i), residual length, residual table):",misses)
```
