```python
from collections import Counter
from itertools import combinations, product
from math import comb

def diagram(r):
    rho = tuple(sorted((*range(1, r + 1), 2, r), reverse=True))
    lengths = [sum(x >= i for x in rho) for i in range(1, r + 1)]
    cells = [(i, j) for i in reversed(range(r)) for j in range(lengths[i])]
    idx = {u: a for a, u in enumerate(cells)}
    A = sum(comb(x, 2) for x in rho)
    N = sum(i*x for i, x in enumerate(rho))
    attacks, triples, vertical = set(), [], {}
    for a, (i, j) in enumerate(cells):
        below = idx[i-1, j] if i else len(cells)
        arm = lengths[i]-1-j
        leg = sum(w > j for w in lengths[i+1:])
        if i:
            vertical[a, below] = (arm-leg, leg+1)
        for k in range(j+1, lengths[i]):
            b = idx[i, k]
            attacks.add((a, b))
            triples.append((a, b, below))
        if i:
            attacks.update((a, idx[i-1, k]) for k in range(j))
    G = attacks | {ab for ab, (e, _) in vertical.items() if e == 0}
    v, = [ab for ab, (e, _) in vertical.items() if e == 2]
    a, c = v
    w = (a+1, c)
    assert v == (idx[1, 0], idx[0, 0]) and w in G
    assert {e for e, _ in vertical.values()} == {0, 1, 2}
    H, K = G - {w}, G | {v}
    assert (a, a+1) in H
    def neighbors(E, i):
        return {y if x == i else x for x, y in E if x == i or y == i}
    assert neighbors(H, a) - {a+1} == neighbors(H, a+1) - {a}
    for E in (H, G, K):
        ends = [max(neighbors(E, i) | {i}) for i in range(len(cells))]
        assert ends == sorted(ends)
        assert E == {(i, j) for i, m in enumerate(ends) for j in range(i+1, m+1)}
    assert len(H) == A+N
    return rho, cells, A, N, triples, vertical, attacks, H, G, K, v

def graph_exp(colors, E, D):
    if any(colors[a] == colors[b] for a, b in E):
        return None
    return D - sum(colors[a] > colors[b] for a, b in E)

def signed_graph(colors, G, K, D):
    out = Counter()
    x, y = graph_exp(colors, G, D), graph_exp(colors, K, D)
    if x is not None:
        out[x] += 1
        out[x+1] += 1
    if y is not None:
        out[y+1] -= 1
    return out

def hhl_raw(colors, triples, vertical, A):
    # Direct standardization and cyclic triple orientation in (2.5);
    # the output includes q^A but has not been divided by (1-q)^n.
    n = len(colors)
    out = Counter()
    for mask in range(1 << n):
        keys = [4*n*x + (2*n-i if mask >> i & 1 else i)
                for i, x in enumerate(colors)]
        keys.append(max(keys)+1)
        coinv = sum((x < y < z or y < z < x or z < x < y)
                    for a, b, c in triples
                    for x, y, z in [(keys[a], keys[b], keys[c])])
        maj = sum(L for (a, b), (_, L) in vertical.items() if keys[a] > keys[b])
        neg = mask.bit_count()
        out[A + coinv-maj+neg] += (-1)**neg
    return out

for r in (3, 4, 5, 6, 8, 12, 20):
    rho, cells, A, N, triples, vert, attacks, H, G, K, (a, c) = diagram(r)
    n, D = len(cells), A+N
    print("r,n,shift,edges(H,G,K),e-hist:",
          r, n, D, (len(H), len(G), len(K)), sorted(Counter(e for e,L in vert.values()).items()))
    if r > 4:
        continue
    tests = []
    for delta in (-1, 0, 1):
        col = [4*i+4 for i in range(n)]
        col[c] = col[a]+delta
        tests.append(col)
    col = [0]*n
    for i, (row, j) in enumerate(cells):
        col[i] = 100*j + row
    for (i, j), (e, _) in vert.items():
        if e > 0:
            col[j] = col[i]
    tests.extend((col, [j for i,j in cells]))
    for colors in tests:
        assert all(colors[i] != colors[j] for i,j in attacks)
        target = signed_graph(colors, G, K, D)
        lifted = Counter()
        for d, coeff in target.items():
            for j in range(n+1):
                lifted[d+j] += coeff * (-1)**j * comb(n, j)
        assert hhl_raw(colors, triples, vert, A) == lifted
    # Orbitwise, swapping the adjacent true twins of H should eliminate
    # the subtraction, including when exactly one twin has color c.
    for p, q, s in product(range(3), repeat=3):
        colors = list(range(10, n+10))
        colors[a], colors[a+1], colors[c] = p, q, s
        lhs, rhs = Counter(), Counter()
        for _ in range(2):
            lhs.update(signed_graph(colors, G, K, D))
            d = graph_exp(colors, H, D)
            if d is not None:
                rhs[d] += 1
            colors[a], colors[a+1] = colors[a+1], colors[a]
        assert lhs == rhs
    print("rho =", rho, "v (1-based) =", (a+1,c+1),
          "direct HHL words =", len(tests), "twin color triples =", 27)
```
