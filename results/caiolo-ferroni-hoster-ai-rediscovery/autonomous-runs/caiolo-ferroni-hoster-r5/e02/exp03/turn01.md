```python
from itertools import product, combinations
from math import comb, prod
import numpy as np
import sympy as sp

x = sp.Symbol("x")
marks = [(1, 2, 3), (1, 4, 5), (4, 5, 6)]
lines = {sum(1 << (i-1) for i in t)
         for t in combinations(range(1, 8), 3) if t[0] ^ t[1] ^ t[2] == 0}
assert len(lines) == 7 and 7 in lines

def dual_chow(m, relaxed):
    n, shape = sum(m), tuple(v+1 for v in m)
    r = n-3
    c = np.indices(shape)
    supp = sum((c[i] < m[i]).astype(int) << i for i in range(7))
    dep = lines - ({7} if relaxed else set())
    base_rank = np.array([2 if s in dep else min(3, s.bit_count())
                          for s in range(128)])
    rank = c.sum(axis=0) - 3 + base_rank[supp]
    flat = np.ones(shape, dtype=bool)
    for i in range(7):
        lo, hi = [slice(None)]*7, [slice(None)]*7
        lo[i], hi[i] = slice(None, -1), slice(1, None)
        flat[tuple(lo)] &= rank[tuple(hi)] > rank[tuple(lo)]

    levels = [np.flatnonzero((flat & (rank == k)).ravel()) for k in range(r+1)]
    size = prod(shape)
    assert levels[0].tolist() == [0] and levels[r].tolist() == [size-1]
    mult = np.array([prod(comb(v, j) for v, j in zip(m, t))
                     for t in np.ndindex(shape)], dtype=object)

    # F[t] is for one labeled flat of count type t, not its whole orbit.
    F = np.zeros((size, r+1), dtype=object)
    F[0, 0] = 1
    for q in range(r):
        buf = np.zeros((size, q+1), dtype=object)
        buf[levels[q]] = F[levels[q], :q+1]
        z = buf.reshape(shape + (q+1,))
        for i, v in enumerate(m):
            axis = np.moveaxis(z, i, 0)
            for k in range(v, 0, -1):
                for j in range(k):
                    axis[k] += comb(k, j)*axis[j]
        # buf[t] now sums F over all labeled rank-q flats below t.
        for k in range(q+1, r+1):
            idx, d = levels[k], k-q
            term = buf[idx] if d % 2 else -buf[idx]
            for j in range(d+1):
                F[idx, j:j+q+1] += term  # Proposition 4.6

    H, xH = (np.zeros(r+1, dtype=object) for _ in range(2))
    for k, idx in enumerate(levels):
        d = r-k
        term = (-1)**d * (F[idx, :k+1] * mult[idx, None]).sum(axis=0)
        H[d:] += term
        xH[:k+1] += term
    assert H[-1] == xH[0] == 0 and list(xH[1:]) == list(H[:-1])
    h = tuple(map(int, H[:-1]))
    assert h == h[::-1] and h[0] > 0
    return h

def sturm(h):
    p = sp.Poly.from_list(list(reversed(h)), x, domain=sp.QQ).sqf_part()
    seq = [p, p.diff()]
    while True:
        rem = -seq[-2].rem(seq[-1])
        if rem.is_zero:
            break
        seq.append(rem.primitive()[1])  # divide only by positive content
    def variations(vals):
        signs = [sp.sign(v) for v in vals if v != 0]
        return sum(a != b for a, b in zip(signs, signs[1:]))
    vm = variations([(-1)**f.degree() * f.LC() for f in seq])
    vz = variations([f.eval(0) for f in seq])
    vp = variations([f.LC() for f in seq])
    return p.degree(), vm, vz, vp

def gamma(h):
    d, g = len(h)-1, []
    for k in range(d//2+1):
        g.append(h[k] - sum(v*comb(d-2*j, k-j) for j, v in enumerate(g)))
    return tuple(g)

cache, by_n = {}, {}
for a, b in sorted(product(range(1, 5), repeat=2), key=lambda ab: 3*ab[0]+4*ab[1]):
    n = 3*a+4*b
    if not 12 <= n <= 17:
        continue
    for D in marks:
        m = tuple(a if i in D else b for i in range(1, 8))
        pair = []
        for relaxed in (False, True):
            key = m, relaxed
            if key not in cache:
                h = dual_chow(m, relaxed)
                cache[key] = h, gamma(h), sturm(h)
            h, g, stat = cache[key]
            pair.append((g, stat))
            by_n.setdefault(n, []).append(g)
            degree, vm, vz, vp = stat
            if vm-vz != degree or vz != vp:
                print("CANDIDATE", D, a, b, relaxed, "H ascending:", h,
                      "sqf degree, V(-inf), V(0), V(+inf):", stat, flush=True)
        (g0, s0), (g1, s1) = pair
        delta = tuple(v-u for u, v in zip(g0, g1))
        assert delta[0] == prod(m[:3])
        print("n,a,b,D", n, a, b, D, "Sturm (sqf degree,V-,V0,V+) Fano/relaxed",
              s0, s1, "delta gamma[0]", delta[0],
              "all gamma entries strictly increased", min(delta) > 0, flush=True)
        if n == 17 and D == marks[0]:
            print("gamma ascending, Fano / relaxed:", g0, g1, flush=True)

# Look for a short sign certificate shared by all cases of each given size.
for n, gs in sorted(by_n.items()):
    d = len(gs[0])-1
    def sign_at(g, u):
        p, q = int(u.p), int(u.q)
        v = sum(z*p**j*q**(d-j) for j, z in enumerate(g))
        return (v > 0) - (v < 0)
    cuts, last = [], (-1)**d
    for e in range(18, -31, -1):
        for j in (7, 6, 5, 4):
            u = -sp.Rational(j, 4)*sp.Integer(2)**e
            if all(sign_at(g, u) == -last for g in gs):
                cuts.append(u)
                last = -last
            if len(cuts) == d-1:
                break
        if len(cuts) == d-1:
            break
    certified = (len(cuts) == d-1 and last == -1 and all(g[0] > 0 and g[-1] > 0 for g in gs))
    print("n", n, "common alternating gamma signs at -inf, cuts, 0:",
          cuts, "certified:", certified)
```
