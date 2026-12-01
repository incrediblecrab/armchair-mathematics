```python
from functools import cache
from math import comb
import sympy as sp

t = sp.Symbol("t")

def C(n, k):
    return comb(n, k) if 0 <= k <= n else 0

def rank(r, s, relax_all):
    a, b, f = s
    if f:
        return min(r, a + b + f + 1)
    return a + b - int(not relax_all and a + b == r and b % 2 == 1)

def flat_types(r, relax_all):
    flats = []
    for f in range(r + 1):
        for a in range(r - f + 1):
            for b in range(r - f - a + 1):
                s = (a, b, f)
                q = rank(r, s, relax_all)
                extensions = []
                if a + b + f < r:
                    extensions.extend([(a + 1, b, f), (a, b + 1, f)])
                if a:
                    extensions.append((a - 1, b, f + 1))
                if b:
                    extensions.append((a, b - 1, f + 1))
                if all(rank(r, u, relax_all) > q for u in extensions):
                    flats.append((q, s))
    return sorted(flats)

@cache
def contained(s, parent):
    a, b, f = s
    A, B, F = parent
    if f > F or a + b + f > A + B + F:
        return 0
    u = F - f
    # i counts a-only child legs taken from full parent legs.
    return comb(F, f) * sum(
        comb(A, a - i) * comb(u, i) * C(B + u - i, b)
        for i in range(max(0, a - A), min(a, u) + 1)
    )

def spike_H(r, relax_all):
    known = []
    for h, parent in flat_types(r, relax_all):
        if h == 0:
            known.append((h, parent, [1]))
            continue
        layers = [[0] * (h - g + 1) for g in range(h + 1)]
        for q, s, poly in known:
            if q >= h:
                continue
            n = contained(s, parent)
            if n:
                layer = layers[h - q]
                for j, v in enumerate(poly):
                    layer[j] += n * v
        F = [0] * (h + 1)
        for g in range(1, h + 1):
            for j, v in enumerate(layers[g]):
                w = (-1)**(g + 1) * v
                for shift in range(g + 1):
                    F[j + shift] += w
        assert F == F[::-1]
        if h == r:
            assert parent == (0, 0, r)
            H, xH = F.copy(), F.copy()
            for g in range(1, r + 1):
                for j, v in enumerate(layers[g]):
                    H[j + g] += (-1)**g * v
                    xH[j] += (-1)**g * v
            assert H[-1] == 0 and xH == [0] + H[:-1] and H[:-1] == H[:-1][::-1]
            return H[:-1]
        known.append((h, parent, F))
    raise AssertionError("Missing top flat")

@cache
def eulerian(n):
    if n == 0:
        return (1,)
    p = eulerian(n - 1)
    return tuple((j + 1) * (p[j] if j < len(p) else 0)
                 + (n - j) * (p[j - 1] if j else 0) for j in range(n))

def uniform_F(q, n):
    p = [comb(n - 1, q - 1)] + [0] * q
    for j in range(q):
        m = comb(n, j) * comb(n - j - 1, q - j - 1)
        for i, v in enumerate(eulerian(j)):
            for shift in range(1, q - j + 1):
                p[i + shift] += m * v
    return p

def gamma(h):
    p = h.copy()
    n = len(p) - 1
    out = []
    for j in range(n // 2 + 1):
        v = p[j]
        out.append(v)
        for i in range(n - 2*j + 1):
            p[j + i] -= v * comb(n - 2*j, i)
    assert not any(p)
    return tuple(out)

def as_poly(coeffs):
    return sp.Poly.from_list(list(reversed(coeffs)), gens=t, domain=sp.ZZ)

def cut_certificate(rows):
    if any(roots is None for _, roots in rows):
        return None
    d = rows[0][0].degree()
    cuts = []
    for i in reversed(range(d - 1)):
        lo = max(roots[i][1] for _, roots in rows)
        hi = min(roots[i + 1][0] for _, roots in rows)
        if lo >= hi:
            return None
        powers = [-sp.Integer(2)**e for e in range(-80, 81)
                  if lo < -sp.Integer(2)**e < hi]
        if powers:
            cut = powers[len(powers)//2]
        else:
            den = 1
            while sp.floor(lo * den) + 1 >= hi * den:
                den *= 2
            cut = (sp.floor(lo * den) + 1) / den
        cuts.append(cut)
    for p, _ in rows:
        assert p.eval(0) > 0 and p.LC() > 0
        assert all((-1)**i * p.eval(c) > 0 for i, c in enumerate(cuts, 1))
    return cuts

rows_by_rank = {}
for r in range(7, 19):
    K = 2**(r - 1)
    h0 = spike_H(r, False)
    hK = spike_H(r, True)
    delta = [r*a - b for a, b in zip(uniform_F(r-1, r-1), uniform_F(r-1, r))]
    assert hK == [a + K*b for a, b in zip(h0, delta)]
    A, D = gamma(h0), gamma(delta)
    print("r =", r, "gamma_0 =", A, "gamma_per_relaxation =", D)
    rows = []
    for k, h in ((0, h0), (K, hK)):
        p = as_poly(gamma(h))
        iv = p.intervals(eps=sp.Rational(1, 2**48))
        if (p.degree() != (r-1)//2 or len(iv) != p.degree()
                or any(m != 1 or ab[1] >= 0 for ab, m in iv)):
            Q = as_poly(h).sqf_part()
            print("Endpoint requiring inspection:", r, k, "H ascending:", h,
                  "square-free degree:", Q.degree(),
                  "real zeros:", Q.count_roots(-sp.oo, sp.oo),
                  "positive zeros:", Q.count_roots(0, sp.oo))
            rows.append((p, None))
        else:
            rows.append((p, [ab for ab, m in iv]))
    rows_by_rank[r] = rows
    print("  common cuts from zero outward:", cut_certificate(rows))
    if all(iv is not None for _, iv in rows):
        u, v = rows[0][1], rows[1][1]
        print("  gamma root shifts, leftmost first:",
              "".join(">" if a[1] < b[0] else "<" if b[1] < a[0] else "?"
                      for a, b in zip(u, v)))

for r in range(7, 19, 2):
    print("Joint cuts for ranks", r, r+1, ":",
          cut_certificate(rows_by_rank[r] + rows_by_rank[r+1]))
print("Integer (rank,k) settings:", sum(2**(r-1) + 1 for r in range(7, 19)))
```
