```python
from fractions import Fraction
import networkx as nx

def bounds(parents, t):
    g = nx.Graph((p, v) for v, p in enumerate(parents, 1))
    hosts = [v for v in range(9) for _ in range(3 - g.degree(v))]
    for i, v in enumerate(hosts, 9):
        g.add_edge(i, v)
    d = dict(nx.all_pairs_shortest_path_length(g))
    cells = [(i, 0) for i in range(9)] + [
        (i, a) for i in range(9, 20) for a in range(t + 1)]
    w = [1 << b for j, b in cells]
    n = sum(w)
    assert n == 11 * 2**(t + 1) - 2

    def row(i, a):
        for (j, b), wb in zip(cells, w):
            shared = wb - (wb >> min(a, b)) if i == j else 0
            yield wb * (a + b + d[i][j]) - 2 * shared

    z = [sum(row(i, a)) for i, a in cells]
    y = [sum(r * v for r, v in zip(row(i, a), z)) for i, a in cells]
    m2 = sum(c * v * v for c, v in zip(w, z))
    m3 = sum(c * v * u for c, v, u in zip(w, z, y))
    m4 = sum(c * u * u for c, u in zip(w, y))
    return Fraction(m3, n * m2), Fraction(m4, n * m3)

T, C = [0,1,2,1,0,5,5,0], [0,0,0,1,1,2,2,3]
margins = [bounds(T, t)[0] - bounds(C, t)[1] for t in range(30)]
v = min(margins)
print("t=0..29, least k=1 certified normalized margin:", v)
print("attained at t =", margins.index(v), "; floor(10^9 * margin) =", (10**9 * v).__floor__())
```
