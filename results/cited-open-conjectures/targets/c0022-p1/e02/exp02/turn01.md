```python
from collections import Counter
from itertools import combinations
from math import prod
import numpy as np
import sympy as S

x = S.symbols("x")

def hecke(m, W, ix, qs, qt):
    n = len(W)
    I = np.eye(n, dtype=object)
    long = W[-1]
    other_long = long.translate(str.maketrans("st", "ts"))
    simple = {}
    for g, p in (("s", qs), ("t", qt)):
        M = np.zeros_like(I)
        for j, w in enumerate(W):
            if w == long and w[-1] != g:
                w = other_long
            if w.endswith(g):
                M[ix[w[:-1]], j] = p
                M[j, j] = p - 1
            else:
                v = w + g
                M[ix[long if len(v) == m else v], j] = 1
        simple[g] = M
    # Column j is the expansion of T_j T_w in the unnormalized basis.
    T = [I]
    for w in W[1:]:
        T.append(simple[w[-1]] @ T[ix[w[:-1]]])
    assert np.array_equal(T[-1], simple[other_long[-1]] @ T[ix[other_long[:-1]]])
    weights = np.array([prod(qs if g == "s" else qt for g in w) for w in W],
                       dtype=object)
    for j, M in enumerate(T):
        assert np.array_equal(M[:, 0], I[:, j])
        assert np.array_equal(weights @ M, weights[j] * weights)
    return T

def shells(M):
    seen = {0}
    layer = [0]
    out = []
    while layer:
        out.append(layer)
        reached = set(np.flatnonzero(np.any(M[:, layer] != 0, axis=1)).tolist())
        layer = sorted(reached - seen)
        seen.update(layer)
    return out, len(seen) == len(M)

def spectral_certificate(B):
    d = B.rows - 1
    P = lambda z: S.Poly(z, x, domain=S.QQ)
    char = P(B.charpoly(x).as_expr())
    roots = char.intervals(eps=S.Rational(1, 1000))
    assert len(roots) == d + 1 and all(mult == 1 for _, mult in roots)
    (a, b), _ = roots[-2]
    f, = [g for g, _ in char.factor_list()[1]
          if (g.eval(a) == 0 if a == b else g.count_roots(a, b) == 1)]

    one = P(1)
    u = [one]
    for h in range(d):
        v = P(x - B[h, h]) * u[h]
        if h:
            v -= B[h, h-1] * u[h-1]
        u.append(v.mul_ground(1 / B[h, h+1]).rem(f))
    assert (P(x - B[d, d]) * u[d] - B[d, d-1] * u[d-1]).rem(f).is_zero

    def sign_at_theta(p):
        p = p.rem(f)
        if p.is_zero:
            return 0
        l, r = a, b
        while True:
            lo = hi = 0
            for c in p.all_coeffs():
                bounds = (lo*l, lo*r, hi*l, hi*r)
                lo, hi = min(bounds) + c, max(bounds) + c
            if lo > 0 or hi < 0:
                return 1 if lo > 0 else -1
            assert l < r
            l, r = f.refine_root(l, r, eps=(r-l)/4)

    eligible = range(d//2 + 1, d + 1)
    scores = {}
    for i in eligible:
        assert sign_at_theta(one - u[i]) == 1
        scores[i] = (i*i * (one-u[1]) * S.invert(one-u[i], f)).rem(f).as_expr()
    signs = {(i, j): sign_at_theta(i*i*(one-u[j]) - j*j*(one-u[i]))
             for i, j in combinations(eligible, 2)}
    witnesses = [i for i in eligible if i <= d-2 and
                 all(signs[i, e] == 1 for e in (d-1, d))]
    return f.as_expr(), (a, b), scores, signs, witnesses

for m, parameters in ((6, [(q, q) for q in (3, 5, 7, 11)]),
                      (8, [(q, q*q) for q in (2, 8, 32)])):
    W = [""] + [("st"*m if g == "s" else "ts"*m)[:h]
                for h in range(1, m) for g in "st"] + [("st"*m)[:m]]
    ix = {w: j for j, w in enumerate(W)}
    inv = [ix[w[::-1]] if len(w) < m else j for j, w in enumerate(W)]
    atoms = [sorted({j, inv[j]}) for j in range(1, len(W)) if j <= inv[j]]
    moves, matrices = [], []
    for qs, qt in parameters:
        T = hecke(m, W, ix, qs, qt)
        moves.append([sum((T[j] for j in atom), np.zeros_like(T[0])) for atom in atoms])
        matrices.append(np.zeros_like(T[0]))
        adj = T[ix["s"]] + T[ix["t"]]
        within = adj[:, [ix["s"], ix["t"]]].sum(axis=1)
        assert (within[ix["s"]], within[ix["t"]]) == (qs-1, qt-1)

    disconnected, diameters = 0, Counter()
    regular = [Counter() for _ in parameters]
    ntests = (1 << len(atoms)) - 1
    for t in range(1, ntests + 1):
        mask = t ^ (t >> 1)
        flip = (t & -t).bit_length() - 1
        for z, M in enumerate(matrices):
            if mask & (1 << flip):
                M += moves[z][flip]
            else:
                M -= moves[z][flip]
        # All positive thicknesses here exceed one, so supports are identical.
        layers, connected = shells(matrices[0])
        if not connected:
            disconnected += 1
            continue
        d = len(layers) - 1
        diameters[d] += 1
        U = [W[j] for h, atom in enumerate(atoms) if mask & (1 << h) for j in atom]
        for z, (params, M) in enumerate(zip(parameters, matrices)):
            counts = np.column_stack([M[:, C].sum(axis=1) for C in layers])
            if any(not np.all(counts[C, :] == counts[C[0], :]) for C in layers):
                continue
            B = S.Matrix(counts[[C[0] for C in layers], :].tolist())
            assert all(sum(B.row(h)) == B[0, 1] for h in range(d+1))
            assert all(B[h, j] == 0 for h in range(d+1) for j in range(d+1)
                       if abs(h-j) > 1)
            regular[z][d] += 1
            f, interval, scores, signs, witnesses = spectral_certificate(B)
            if d >= 5:
                print("SURVIVOR", m, params, "U", U, "d", d,
                      "b", [B[h, h+1] for h in range(d)],
                      "c", [B[h, h-1] for h in range(1, d+1)])
                print("theta polynomial and isolator:", f, interval,
                      "R_i at x=theta:", scores,
                      "sign(R_i-R_j):", signs, "witnesses:", witnesses)
    assert disconnected + sum(diameters.values()) == ntests
    print("TYPE", m, "nonempty inverse-closed unions", ntests,
          "disconnected", disconnected, "connected by diameter", dict(sorted(diameters.items())))
    for params, counts in zip(parameters, regular):
        print("parameters", params, "connected distance-regular by diameter",
              dict(sorted(counts.items())))
```
