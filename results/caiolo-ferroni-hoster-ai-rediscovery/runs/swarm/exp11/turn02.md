```python
from collections import defaultdict
from math import comb
import sympy as sp

x = sp.Symbol("x")
for n in (4, 5, 6):
    edges = [(u, v) for u in range(3) for v in range(3, 6) if (u, v) != (0, 3)]
    path = [0, *range(6, n + 5), 3]
    for u, v in zip(path, path[1:]):
        edges.extend([(u, v), (u, v)])
    m, r = len(edges), n + 4
    full = (1 << m) - 1

    # Graphic nullity of every literal edge subset, without any orbit compression.
    nu = bytearray(full + 1)
    for mask in range(1, full + 1):
        parent = list(range(n + 5))
        s = mask
        z = 0
        while s:
            e = s & -s
            s ^= e
            u, v = edges[e.bit_length() - 1]
            while u != parent[u]:
                u = parent[u]
            while v != parent[v]:
                v = parent[v]
            if u == v:
                z += 1
            else:
                parent[u] = v
        nu[mask] = z

    # Removing all bridges produces the complement of the cographic closure.
    cyclic_part = {}
    def trim(mask):
        if mask not in cyclic_part:
            kept = 0
            s = mask
            while s:
                e = s & -s
                s ^= e
                if nu[mask ^ e] < nu[mask]:
                    kept |= e
            cyclic_part[mask] = kept
        return cyclic_part[mask]

    assert nu[full] == r and trim(full) == full
    # Theorem 4.9 using the minimum-new-edge EL labeling. Keep individual
    # previous labels, admitting no consecutive ascents and no final ascent.
    layer = {full: {(-1, False, 0): 1}}
    counts = [1]
    for step in range(1, r + 1):
        nxt = {}
        for mask, histories in layer.items():
            children = set()
            s = mask
            while s:
                e = s & -s
                s ^= e
                children.add(trim(mask ^ e))
            for child in children:
                assert nu[child] == nu[mask] - 1
                diff = mask ^ child
                label = (diff & -diff).bit_length() - 1
                acc = nxt.setdefault(child, defaultdict(int))
                for (prev, last_asc, j), w in histories.items():
                    asc = prev >= 0 and prev < label
                    if asc and (last_asc or step == r):
                        continue
                    acc[label, asc, j + int(asc)] += w
        layer = nxt
        counts.append(len(layer))
    assert set(layer) == {0}
    g = [0] * ((r - 1)//2 + 1)
    for (_, _, j), w in layer[0].items():
        g[j] += w
    d = r - 1
    h = [sum(a * comb(d - 2*j, k-j) for j,a in enumerate(g) if j <= k <= d-j)
         for k in range(d + 1)]
    forest_sum = sum((-1)**s.bit_count() for s in range(full+1) if nu[s] == 0)
    assert h[0] == (-1)**r * forest_sum == 20 * 2**n - 6
    p = sp.Poly.from_list(h[::-1], x, domain=sp.ZZ)
    st = p.sturm()
    def variations(signs):
        v = [sp.sign(s) for s in signs if s]
        return sum(a != b for a,b in zip(v, v[1:]))
    vminus = variations([q.LC() * (-1)**q.degree() for q in st])
    vzero = variations([q.TC() for q in st])
    print("n =", n, "literal flat counts by rank:", counts, "gamma:", g,
          "H coefficients through center:", h[:d//2+1],
          "full H Sturm V(-inf),V(0):", (vminus,vzero), flush=True)
    assert vminus-vzero == d
```
