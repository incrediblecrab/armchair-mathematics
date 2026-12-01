```python
from math import comb, factorial, gcd, prod
from functools import reduce
from collections import Counter
import sympy as sp

z = sp.Symbol("z")
ranks = [[i + 1 for i in range(6) if m >> i & 1] for m in range(64)]
stable = [s for s in range(32) if not (s & (s << 1))]

# Theorem 4.9, with flag h obtained by inclusion-exclusion from flag f.
weights = []
for m in range(64):
    w = [0] * 4
    for s in stable:
        c = 63 ^ s
        if m & c == m:
            w[s.bit_count()] += (-1)**(c.bit_count() - m.bit_count())
    weights.append(w)

def flag_table(q):
    p = [q**i for i in range(7)]
    D = prod(p[6] - p[t] for t in range(6))
    table = {}
    for m in range(1, 64):
        rs = ranks[m]
        den = prod(p[b] - p[t] for a, b in zip([0] + rs, rs)
                   for t in range(a, b))
        assert D % den == 0
        key = rs[0], rs[-1]
        w = table.setdefault(key, [0]*4)
        for j in range(4):
            w[j] += (D // den) * weights[m][j]
    return p, D, table

def scaled_gamma(data, N, K):
    p, D, table = data
    g = [D*w for w in weights[0]]
    for (i, j), w in table.items():
        first = prod(N-p[t] for t in range(i)) - prod(K-p[t] for t in range(i))
        f = first * prod(N-p[t] for t in range(i, j))
        for b in range(4):
            g[b] += w[b]*f
    return g

def interpolate6(values):
    # Return 6! times the polynomial on the equally spaced nodes 0,...,6.
    coeff = [0]*7
    basis = [1]
    for j in range(7):
        a = (720 // factorial(j))*values[0]
        for k, v in enumerate(basis):
            coeff[k] += a*v
        values = [b-a for a,b in zip(values, values[1:])]
        basis = [a-j*b for a,b in zip([0]+basis, basis+[0])]
    return coeff

def disc(a,b,c,d):
    return b*b*c*c - 4*a*c**3 - 4*b**3*d - 27*a*a*d*d + 18*a*b*c*d

def search():
    qs = [q for q in range(2, 65) if len(sp.factorint(q)) == 1]
    hs = list(range(1, 13)) + [16, 24, 32]
    stats = Counter()
    exceptions = []
    for q in qs:
        data = flag_table(q)
        for h in hs:
            n0 = max(7, h)
            N0, K0 = q**n0, q**(n0-h)
            vals = [scaled_gamma(data, N0*(1+t), K0*(1+t)) for t in range(7)]
            polys = [interpolate6(list(v)) for v in zip(*vals)]
            scale = reduce(gcd, (v for p in polys for v in p))
            P = [sp.Poly.from_list([v//scale for v in reversed(p)], z, domain=sp.ZZ)
                 for p in polys]
            F = disc(*P)
            assert F.degree() <= 24
            if (q,h) == (2,1):
                g = [v//data[1] for v in vals[0]]
                assert all(v % data[1] == 0 for v in vals[0])
                print("sample (q,n,k)=(2,7,6): gamma ascending =", g,
                      "discriminant =", disc(*g), flush=True)
            if F.eval(0) > 0 and all(v >= 0 for v in F.all_coeffs()):
                stats["positive on whole admissible half-line by shifted coefficients"] += 1
                continue
            if F.is_zero:
                stats["identically zero discriminant"] += 1
                continue
            # z=N/N0-1. Beyond the last isolating interval the sign is constant.
            intervals = F.intervals(inf=0, eps=sp.Rational(1,8))
            last = max([iv[1] for iv,mul in intervals]+[0])
            n = n0
            while True:
                u = q**(n-n0)-1
                if F.eval(u) < 0:
                    vals = scaled_gamma(data, q**n, q**(n-h))
                    assert all(v % data[1] == 0 for v in vals)
                    g = [v//data[1] for v in vals]
                    print("COUNTEREXAMPLE (q,n,k) =", (q,n,n-h),
                          "gamma ascending =", g, "discriminant =", disc(*g))
                    return
                if u > last:
                    break
                n += 1
            stats["excluded by isolation and exact power tests"] += 1
            if len(exceptions) < 8:
                exceptions.append((q,h,intervals))
    print("q =", qs, "h =", hs, "slice counts =", dict(stats))
    print("first slices needing isolation (in z=N/N0-1):", exceptions)

search()
```
