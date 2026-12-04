```python
from fractions import Fraction as Q
from math import lcm
from collections import Counter

F = 38
M = 9*F//2
N = M-F+2
# Inputs from the earlier ear and disk exclusions for a least obstruction.
forbidden = {(2,4), (2,6), (4,4), (4,6), (6,4), (8,4)}
regions = [(r,d) for r in range(1,F+1) for d in range(4,9*r+1)
           if (r-d)%2 == 0 and (r%2 == 0 or d >= 9)
           and (r,d) not in forbidden]
def slack2(p):
    r,d = p
    return r+2*d-18
assert min(map(slack2,regions)) == 0

# For a connected minimum-degree-two subgraph, 2q = 2 - sum(slack2).
small = [p for p in regions if slack2(p) <= 2]
def profiles(rem=F, budget=2, start=0, prefix=()):
    if not rem:
        yield prefix
        return
    for i in range(start,len(small)):
        p = small[i]
        if p[0] <= rem and slack2(p) <= budget:
            yield from profiles(rem-p[0], budget-slack2(p), i, prefix+(p,))

P = list(profiles())
def q(p):
    twice = 2-sum(map(slack2,p))
    assert twice%2 == 0
    return twice//2
positive = [p for p in P if q(p) == 1]
eq = sorted({t for p in positive for t in p}, key=lambda t:t[1])
assert eq == [(10,4),(6,6),(2,8)]
positive_edges = set()
for p in positive:
    twice_e = sum(d for r,d in p)
    assert twice_e == 9*len(p)-19 and twice_e%2 == 0
    positive_edges.add(twice_e//2)
assert min(positive_edges) == 13
outside = F-max(r for r,d in eq)
outside_slack2 = min(slack2(p) for p in regions if p[0] >= outside)
assert outside_slack2 > 2
print("connected nonnegative arithmetic profiles by q:", sorted(Counter(map(q,P)).items()))
print("positive face counts:", sorted({len(p) for p in positive}),
      "edge counts:", sorted(positive_edges))
print("disjoint core: exterior r >=", outside, "forces doubled slack >=", outside_slack2,
      "vs allowed 2; largest r in any nonnegative profile:", max(r for p in P for r,d in p))

delta = Q(1,819)
x = {0:Q(1,9)-delta}
x.update({d:Q(1,9)+Q(d,18-d)*delta for r,d in eq})
unit = lcm(7,*(a.denominator for a in x.values()))
X = {d:int(a*unit) for d,a in x.items()}
cap = unit//7
print("integer units:", unit, "vertex capacity:", cap, "edge demands (0=core):", X)

# All possible nonempty core cuts, using a superset of realizable (n,e).
cuts = [(cap*n-X[0]*e,n,e) for n in range(1,N+1)
        for e in range(min(M,n*(n-1)//2)+1)
        if 7*e <= 9*n or (7*e == 9*n+1 and e in positive_edges)]
assert min(cuts)[0] >= 0
print("minimum core cut (spare units,n,e):", min(cuts))

upper = []
for r,d in eq:
    m = (9*r-d)//2
    v = m-r+1
    # e counts precisely the edges whose allowed interior endpoints all lie in U.
    pairs = [(u,e) for u in range(1,v+1) for e in range(m+1) if 9*u-7*e >= 1]
    worst = min((cap*u-X[d]*e,u,e) for u,e in pairs)
    surcharge = Q(m*d,18-d)
    bound = min(Q(9*u-7*e,63)*Q(18-d,e*d) for u,e in pairs if e)
    assert worst[0] >= 0 and surcharge <= 13
    upper.append(bound)
    print("region", (r,d), "interior (v,m)", (v,m), "surcharge/delta <=", surcharge,
          "minimum cut (spare units,u,e)", worst, "delta ceiling", bound)
print("delta interval certified by integer cut relaxation:",
      Q(1,63*min(positive_edges)), min(upper))

# Enumerate rooted perimeter words up to vertex relabeling. This is a superset
# of facial walks: bipartite, cyclically nonbacktracking, no repeated dart.
def rims(d,w=(0,)):
    if len(w) == d:
        if (all(w[i] != w[(i+2)%d] for i in range(d))
                and len(set(zip(w,w[1:]+w[:1]))) == d):
            yield w
        return
    for a in range(max(w)+2):
        if a in w and (w.index(a)-len(w))%2:
            continue
        if len(w)>=2 and a == w[-2]:
            continue
        yield from rims(d,w+(a,))

for r,d in eq:
    counts = Counter()
    credits = {}
    for w in rims(d):
        kind = "simple" if len(set(w)) == d else "repeated"
        counts[kind] += 1
        for a in set(w):
            for b in set(w):
                arcs = {min((i-j)%d,(j-i)%d) for i in range(d) for j in range(d)
                        if w[i] == a and w[j] == b}
                assert len({h%2 for h in arcs}) == 1
                t = min(arcs)
                assert t <= d//2 and (a != b or t == 0)
                # A parity-disagreeing excursion plus this arc is an odd
                # closed walk, so its excursion length is at least 9-t.
                credit = (9-t)*(X[d]-X[0])
                credits[kind] = min(credits.get(kind,credit),credit)
                assert 9*X[0]+credit >= unit
    print("perimeter", d, "rooted word counts", dict(counts),
          "minimum excursion credit", credits, "required", unit-9*X[0])

assert 9*min(X[d] for r,d in eq) >= unit
print("odd cycles avoiding core: minimum certified units", 9*min(X[d] for r,d in eq))
print("bipartition-side marginal >=", (1-Q(cap,unit))/2)
```
