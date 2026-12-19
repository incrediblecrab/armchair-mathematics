```python
from collections import Counter
from functools import lru_cache
from itertools import product
from math import isqrt
import networkx as nx
import sympy as sp

def histogram(a):
    k = len(a)
    L = 2 + k % 2
    b = (0,) + a + (0,)
    d = [2 + x + y for x, y in zip(b, b[1:])]
    s = [2 + b[i] + b[i+2] for i in range(k)]
    h = Counter([2*d[0], 2*d[-1]])
    h[4] += L - 2
    for i, t in enumerate(a):
        h[d[i]*d[i+1]] += 1
        if t:
            h[s[i]*d[i]] += t
            h[s[i]*d[i+1]] += t
            if i and a[i-1]:
                h[s[i-1]*s[i]] += a[i-1]*t
    return h, (k + L)//2

def direct(a):
    N = len(a) + 2 + len(a) % 2
    g = nx.cycle_graph(N)
    prev = []
    for i, t in enumerate(a):
        cur = [(i, j) for j in range(t)]
        g.add_edges_from((u, v) for u in cur for v in [i, i+1] + prev)
        prev = cur
    return Counter(g.degree[u]*g.degree[v] for u, v in g.edges), nx.radius(g)

checks = 0
for k in range(1, 5):
    for a in product(range(3), repeat=k):
        assert histogram(a) == direct(a)
        checks += 1
print("Direct graph/BFS checks:", checks)

S = 10**22
@lru_cache(None)
def scaled(d):
    return isqrt(S*S//d)

def radical(h):
    return sum((sp.Integer(c)/sp.sqrt(d) for d, c in h.items()), sp.S.Zero)

best = {}
def record(group, a, h, lo, hi):
    if group in best:
        A, H, lower, upper, ties = best[group]
        if lo > upper:
            return
        if hi >= lower:
            delta = sp.S.Zero if h == H else sp.simplify(radical(h) - radical(H))
            if delta == 0:
                best[group] = A, H, lower, upper, ties+1
                return
            if delta.is_positive:
                return
            assert delta.is_negative, (a, A, delta)
    best[group] = a, h, lo, hi, 1

alphabet = (0, 1, 2, 3, 8, 64)
signs = Counter()
for k in range(1, 8):
    for a in product(alphabet, repeat=k):
        h, r = histogram(a)
        h[4] -= 2*r  # 1/sqrt(4) = 1/2, so h now represents R - rad
        h = {d:c for d,c in h.items() if c}
        v = sum(c*scaled(d) for d,c in h.items())
        e = sum(abs(c) for d,c in h.items())
        lo, hi = v-e, v+e
        sign = 1 if lo > 0 else -1 if hi < 0 else int(sp.sign(radical(h)))
        signs[sign] += 1
        if sign < 0:
            print("COUNTEREXAMPLE:", a, "rad =", r, "gap =", radical(h))
            raise SystemExit
        if any(a):
            record("nonempty", a, h, lo, hi)
            if len(set(a) - {0}) >= 2:
                record("two distinct positive widths", a, h, lo, hi)

print("Exact signs of R - rad:", dict(signs))
for group, (a, h, _, _, ties) in best.items():
    print(group, "minimizer =", a, "gap =", radical(h), "ties =", ties)
```
