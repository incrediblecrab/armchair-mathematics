```python
from itertools import permutations, product, combinations
from collections import Counter
import sympy as sp

# Hamming-2 demands form two disjoint K4s. In each sorted K4 the
# divergence coefficients are (-3,-1,+1,+3). Route two units each
# way between the K4s on unit edges, then route the residual inside.
even = [i for i in range(8) if i.bit_count() % 2 == 0]
odd = [i for i in range(8) if i.bit_count() % 2 == 1]
d = lambda x, y: (x ^ y).bit_count()

def send_two(src, dst):
    for i, j in combinations(range(4), 2):
        for k, l in permutations(range(4), 2):
            if d(src[i], dst[k]) == d(src[j], dst[l]) == 1:
                return [(src[i], dst[k]), (src[j], dst[l])]
    raise AssertionError("no partial matching")

def demands(order):
    a, b, c, e = order
    return [e,e,e,c], [a,a,a,b]

hist = Counter()
for E, O in product(permutations(even), permutations(odd)):
    se, te = demands(E)
    so, to = demands(O)
    flow = send_two(se, to) + send_two(so, te)
    for x, y in flow:
        (se if x in even else so).remove(x)
        (te if y in even else to).remove(y)
    flow += list(zip(se,te)) + list(zip(so,to))
    div = Counter(x for x,y in flow)
    div.subtract(y for x,y in flow)
    assert all(div[x] == s for order in [E,O] for x,s in zip(order,[-3,-1,1,3]))
    hist[tuple(sorted(d(x,y) for x,y in flow))] += 1
print("exact routing length profiles (squared lengths):", hist)
upper = (4 + 4*sp.sqrt(2))/(12*sp.sqrt(2))

# A dual potential distribution: randomize this one potential by all
# bit flips and coordinate permutations. Pair profiles then depend only
# on Hamming length. Exact comparisons in the real algebraic numbers.
a = [sp.sqrt(i+1)-sp.sqrt(i) for i in range(3)]
g = [sum(a[i] for i in range(3) if x >> i & 1) for x in range(8)]
profiles = []
for k in range(1,4):
    gains = [abs(g[x]-g[y])/sp.sqrt(k) for x,y in combinations(range(8),2) if d(x,y)==k]
    assert all(sp.simplify(1-z).is_nonnegative for z in gains)
    profiles.append(sp.simplify(sum(gains)/len(gains)))
assert all(sp.simplify(z-upper).is_nonnegative for z in profiles)
assert sp.simplify(profiles[1]-upper) == 0
print("dual profiles:", profiles, "exact minimax:", sp.simplify(upper))
```
