```python
from itertools import product
from math import comb, prod
import numpy as np
import sympy as sp

y = sp.Symbol("y")
bad = {
    sum(1 << (2*i + t[i]) for i in range(5))
    for t in product(range(2), repeat=5) if sum(t) % 2 == 0
}
base_rank = np.array([min(5, u.bit_count()) - int(u in bad)
                      for u in range(1024)], dtype=int)

def compute(m, b):
    c = tuple(m[i] if t == (b if i == 4 else 0) else 1
              for i in range(5) for t in range(2))
    shape = tuple(v + 1 for v in c)
    z = np.indices(shape, sparse=True)
    u = sum((z[j] < c[j]).astype(int) << j for j in range(10))
    rank = sum(z) - 5 + base_rank[u]
    r = int(rank.flat[-1])
    flat = np.ones(shape, dtype=bool)
    for j in range(10):
        f, k = np.moveaxis(flat, j, 0), np.moveaxis(rank, j, 0)
        f[:-1] &= k[:-1] < k[1:]
    masks = [flat & (rank == k) for k in range(r + 1)]
    assert r == sum(m) and masks[0].sum() == masks[r].sum() == 1

    # Z_x(F,G)=(-x)^d. The twisted reverse kernel is Z_x^{-1} Z_1,
    # so A H*=Z_x, where A(F,G)=(-1)^d (1+x+...+x^d).
    def evaluate(x):
        a = [(-1)**d * sum(x**i for i in range(d+1)) for d in range(r+1)]
        rhs = np.zeros(shape, dtype=object)
        for k, mask in enumerate(masks):
            rhs[mask] = (-x)**(r-k)
        for k in range(r, 0, -1):
            v = np.zeros(shape, dtype=object)
            v[masks[k]] = rhs[masks[k]]
            # Sum over containing flats, counting choices of individual copies.
            for j, cap in enumerate(c):
                w = np.moveaxis(v, j, 0)
                for i in range(cap):
                    for h in range(i+1, cap+1):
                        w[i] += comb(cap-i, h-i) * w[h]
            for l in range(k):
                mask = masks[l]
                rhs[mask] -= a[k-l] * v[mask]
        return int(rhs.flat[0])

    # Coefficients are nonnegative for geometric lattices, hence < B.
    total = evaluate(1)
    B = total + 1
    packed = evaluate(B)
    h = []
    for _ in range(r):
        packed, digit = divmod(packed, B)
        h.append(digit)
    assert packed == 0 and h == h[::-1] and sum(h) == total
    independent_sum = sum(
        (-1)**(5-u.bit_count()) * prod(c[j] for j in range(10) if u >> j & 1)
        for u in range(1024) if base_rank[u] == u.bit_count()
    )
    assert h[0] == independent_sum

    D = r-1
    g = []
    for k in range(D//2+1):
        g.append(h[k] - sum(g[j]*comb(D-2*j, k-j) for j in range(k)))
    assert all(h[k] == sum(g[j]*comb(D-2*j, k-j) for j in range(len(g))
                            if 0 <= k-j <= D-2*j) for k in range(r))
    G = sp.Poly.from_list(g[::-1], y)
    sturm = G.sturm()
    signs = [
        [sp.sign(p.LC()) * (-1)**p.degree() for p in sturm],
        [sp.sign(p.eval(0)) for p in sturm],
        [sp.sign(p.LC()) for p in sturm]
    ]
    def variations(s):
        s = [v for v in s if v]
        return sum(a != b for a, b in zip(s, s[1:]))
    V = tuple(variations(s) for s in signs)
    print("m,b,r =", m, b, r, "gamma (ascending) =", g,
          "gcd(G,G') degree =", G.gcd(G.diff()).degree(),
          "V(-inf,0,+inf) =", V, flush=True)
    return G

by_rank = {}
for m in [(2,2,2,2,2), (2,2,2,2,4), (2,2,2,3,3)]:
    G0, G1 = [compute(m,b) for b in (0,1)]
    delta = (G0-G1).as_expr()
    print("G0-G1 =", delta, flush=True)
    assert delta.subs(y,0) == -prod(t-1 for t in m)
    by_rank.setdefault(sum(m), []).extend([G0, G1])

for r, polys in by_rank.items():
    d = polys[0].degree()
    probes = []
    for e in range(-48, 25):
        t = -sp.Integer(2)**e
        if all(sp.sign(p.eval(t)) == (-1)**(len(probes)+1) for p in polys):
            probes.append(t)
            if len(probes) == d-1:
                break
    print("rank", r, "common alternating dyadic probes from 0:", probes,
          "degree exhausted:", len(probes) == d-1
          and all(p.eval(0)>0 and p.LC()>0 for p in polys))
```
