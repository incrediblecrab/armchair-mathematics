```python
from itertools import combinations, product
from collections import Counter

seed = (164,305,168,338,329,196,148,38,11)
V = tuple(range(12))
F = [(0,9),(1,),(2,),(3,),(4,),(5,),(6,10),(7,),(8,11)]
P = {0,2,5,6,7,8}  # outdegree exactly 3; other vertices have indegree exactly 3
e = (1,5)
B = {(u,v): set(product(F[u],F[v])) for u in range(9)
     for v in range(9) if seed[u] & (1<<v)}
E = sorted(set.union(*B.values()) | {(a,b) for f in F for a,b in product(f,f) if a != b})
bit = {a:1<<i for i,a in enumerate(E)}
def mask(arcs):
    return sum(bit[a] for a in arcs)
full = mask(E)
bundle = [(f"bundle {a}->{b}", mask(g), 1, len(g)) for (a,b),g in B.items()]
degree = []
for v in V:
    for side,low in ((0,v in P),(1,v not in P)):
        m = mask(a for a in E if a[side] == v)
        degree.append((("out","in")[side]+str(v), m, 3 if low else 4,
                       3 if low else m.bit_count()))
rules = bundle + degree

# Independent exact fallback: interval propagation on the actual optional arcs.
# lo and hi are respectively forced-present and still-possible arc masks.
def feasible(lo, hi):
    while True:
        old = lo, hi
        for _,m,k,h in rules:
            p, q = (m & lo).bit_count(), (m & hi).bit_count()
            if p > h or q < k:
                return False
            if p == h:
                hi &= ~m | lo
            if q == k:
                lo |= m & hi
        if old == (lo, hi):
            break
    if lo == hi:
        return True
    b = (hi ^ lo) & -(hi ^ lo)
    return feasible(lo|b, hi) or feasible(lo, hi^b)

counts = Counter()
miss_patterns = set()
others = set(V) - set(e)
for S in combinations(sorted(others),2):
    movable = sorted(others - set(S))
    for j in range(1<<len(movable)):
        L = {1} | {v for i,v in enumerate(movable) if j & (1<<i)}
        R = set(V) - set(S) - L
        # Maximal graph with no L->R arc except 1->5.
        hi = full ^ mask(a for a in E if a != e and a[0] in L and a[1] in R)
        miss = sum(1<<i for i,(_,m,k,_) in enumerate(rules)
                   if (m & hi).bit_count() < k)
        miss_patterns.add(miss)
        quot = not (miss & ((1<<len(bundle))-1))
        cap = not (miss >> len(bundle))
        counts["partitions"] += 1
        counts["quotient possible"] += quot
        counts["degree lower bounds possible"] += cap
        counts["both possible"] += quot and cap
        if not miss:
            counts["fully feasible"] += feasible(bit[e], hi)
assert counts["partitions"] == 45*256
for key in ("partitions","quotient possible","degree lower bounds possible",
            "both possible","fully feasible"):
    print(key, counts[key])
if 0 not in miss_patterns:
    # Compact certificate: a sublist of lower bounds that already kills all cuts.
    kept = (1<<len(rules))-1
    for i in range(len(rules)):
        trial = kept ^ (1<<i)
        if all(pattern & trial for pattern in miss_patterns):
            kept = trial
    print("sufficient lower bounds:", [(name,k) for i,(name,_,k,_) in enumerate(rules)
                                       if kept & (1<<i)])
```
