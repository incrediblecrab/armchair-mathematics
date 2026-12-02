```python
from collections import Counter
from itertools import combinations_with_replacement, product
from math import comb, factorial, prod

import numpy as np
import sympy as sp

t = sp.symbols("t")
local = (0, 3, 5, 6, 7)  # empty, three pairs, triple


def attachment_types(k, offset, neighbors):
    types = list(combinations_with_replacement(local, k))
    index = {a: i for i, a in enumerate(types)}
    edges, weights, rows = [], [], []
    for a in types:
        edges.append([(offset + j, v) for j, mask in enumerate(a)
                      for bit, v in enumerate(neighbors) if mask & (1 << bit)])
        weights.append(factorial(k) // prod(factorial(c) for c in Counter(a).values()))
        # Count labeled submasks inside one fixed representative, not its whole orbit.
        choices = [[b for b in local if b & mask == b] for mask in a]
        rows.append(Counter(index[tuple(sorted(b))] for b in product(*choices)))
    assert sum(weights) == 5**k
    return edges, weights, rows


def bridgeless_nullity(n, edges):
    adj = [[] for _ in range(n)]
    for i, (u, v) in enumerate(edges):
        adj[u].append((v, i))
        adj[v].append((u, i))
    disc = [-1] * n
    clock = components = 0
    bridge = False

    def dfs(u, parent_edge):
        nonlocal clock, bridge
        low = disc[u] = clock
        clock += 1
        for v, e in adj[u]:
            if e == parent_edge:
                continue
            if disc[v] < 0:
                child = dfs(v, e)
                bridge |= child > disc[u]
                low = min(low, child)
            else:
                low = min(low, disc[v])
        return low

    for u in range(n):
        if disc[u] < 0:
            components += 1
            dfs(u, -1)
    return -1 if bridge else len(edges) - n + components


def group_zeta(a, axis, rows):
    src = a.swapaxes(0, axis)
    dst = np.zeros_like(src)
    for i, row in enumerate(rows):
        for j, count in row.items():
            dst[i] += src[j] if count == 1 else count * src[j]
    return dst.swapaxes(0, axis)


def sturm_certificate(coeff):
    P = sp.Poly.from_list(coeff[::-1], t, domain=sp.QQ)
    Q = P.sqf_part()
    chain = Q.sturm()

    def variations(values):
        signs = [sp.sign(v) for v in values if v != 0]
        return sum(a != b for a, b in zip(signs, signs[1:]))

    vminus = variations([(-1)**f.degree() * f.LC() for f in chain])
    vzero = variations([f.TC() for f in chain])
    vplus = variations([f.LC() for f in chain])
    assert P.TC() != 0
    return P, (Q.degree(), vminus, vzero, vplus)


def test(p, q, diagonal):
    core = [(0, 1), (1, 2), (2, 3), (3, 0)] + ([(1, 3)] if diagonal else [])
    n = 4 + p + q
    r = len(core) + 3*(p + q) - n + 1
    C = [[e for i, e in enumerate(core) if mask & (1 << i)]
         for mask in range(1 << len(core))]
    P, wp, zp = attachment_types(p, 4, (0, 1, 2))
    Q, wq, zq = attachment_types(q, 4+p, (0, 2, 3))
    shape = (len(C), len(P), len(Q))
    corank = np.empty(shape, dtype=np.int8)
    flats = 0
    for i, c in enumerate(C):
        for j, a in enumerate(P):
            for k, b in enumerate(Q):
                h = bridgeless_nullity(n, c + a + b)
                corank[i, j, k] = h
                if h >= 0:
                    flats += wp[j]*wq[k]
    layers = [corank == s for s in range(r+1)]
    assert layers[0].sum() == layers[r].sum() == 1
    assert layers[0][0, 0, 0] and layers[r][-1, -1, -1]

    # H[A] is H*_[E\A,E]. Start with V, subtract strict terms of KH=V.
    H = np.zeros(shape + (r+1,), dtype=object)
    for s, mask in enumerate(layers):
        H[mask, s] = (-1)**s
    for s, mask in enumerate(layers[:-1]):
        width = max(s, 1)
        z = np.zeros(shape + (width,), dtype=object)
        z[mask] = H[mask, :width]
        if s:
            assert np.all(H[mask, s] == 0)
            assert np.array_equal(z[mask], z[mask][:, ::-1])
        for bit in range(len(core)):
            for i in range(len(C)):
                if i & (1 << bit):
                    z[i] += z[i ^ (1 << bit)]
        z = group_zeta(group_zeta(z, 1, zp), 2, zq)
        for h in range(s+1, r+1):
            gap = h-s
            target = layers[h]
            update = z[target] if gap % 2 else -z[target]
            dest = H[target]
            for shift in range(gap+1):
                dest[:, shift:shift+width] += update
            H[target] = dest

    coeff = list(map(int, H[-1, -1, -1]))
    assert coeff.pop() == 0 and coeff == coeff[::-1]
    d = r-1
    residual = coeff.copy()
    gamma = []
    for j in range(d//2+1):
        g = residual[j]
        gamma.append(g)
        for i in range(d-2*j+1):
            residual[i+j] -= g*comb(d-2*j, i)
    assert not any(residual)
    G, gs = sturm_certificate(gamma)
    _, hs = sturm_certificate(coeff)
    print((p, q, diagonal), "rank", r, "flats", flats, "Gamma ascending", gamma,
          "Sturm (sqf degree,V(-inf),V(0),V(+inf)): Gamma", gs, "H*", hs,
          flush=True)
    return G


groups = {}
for p, q in [(1, 3), (2, 2), (1, 4), (2, 3)]:
    for diagonal in (0, 1):
        G = test(p, q, diagonal)
        groups.setdefault(G.degree(), []).append(G)

# Look for a short sign certificate shared across graphs, in addition to Sturm.
nodes = sorted({-m * sp.Rational(2)**e for e in range(-24, 9) for m in (1, 3)})
for d, polys in groups.items():
    cuts = []
    for u in nodes:
        want = (-1)**(d-len(cuts)-1)
        if all(sp.sign(P.eval(u)) == want for P in polys):
            cuts.append(u)
            if len(cuts) == d-1:
                break
    if len(cuts) == d-1 and all(P.LC() > 0 and P.TC() > 0 for P in polys):
        print("degree", d, "shared alternating-sign nodes:", [-sp.oo, *cuts, 0])
```
