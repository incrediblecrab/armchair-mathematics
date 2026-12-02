```python
from functools import cache
from itertools import accumulate
from math import comb
import sympy as sp
from sympy.polys.rings import ring

def dual(n, r, q, s):
    one = q**0 * s**0

    def gaussians(t):
        rows = [[one]]
        for a in range(1, n + 1):
            p = rows[-1]
            rows.append([one] + [p[k-1] + t**k*p[k] for k in range(1, a)] + [one])
        return rows

    G, J = gaussians(q), gaussians(s)

    @cache
    def revchi(a, b):
        # Product of (1-q^k*x) and (1-s^k*x) for an untruncated interval.
        if a == b == 0:
            return (one,)
        p, t = (revchi(a-1, b), q**(a-1)) if a else (revchi(a, b-1), s**(b-1))
        return (one, *(p[k] - t*p[k-1] for k in range(1, len(p))), -t*p[-1])

    @cache
    def reduced(a, b, d):
        # Truncation preserves revchi coefficients below d; its last coefficient
        # makes revchi(1)=0. Thus signed division by x-1 needs only this prefix.
        return tuple((-1)**(d+1)*v for v in accumulate(revchi(a, b)[:d]))

    H = {}
    for i in range(n, -1, -1):
        for j in range(n, -1, -1):
            d = r-i-j
            if d <= 0:
                continue
            h = list(reduced(n-i, n-j, d))  # unique top, H[top,top]=1
            for a in range(min(n-i, d-1) + 1):
                for b in range(min(n-j, d-1-a) + 1):
                    if a+b == 0:
                        continue
                    m = G[n-i][a]*J[n-j][b]
                    tail = H[i+a, j+b]
                    for k, c in enumerate(reduced(a, b, a+b)):
                        w = m*c
                        for l, v in enumerate(tail):
                            h[k+l] += w*v
            H[i, j] = h
    h = H[0, 0]
    rem = h.copy()
    g = []
    for k in range((r-1)//2 + 1):
        c = rem[k]
        g.append(c)
        for l in range(r-2*k):
            rem[k+l] -= comb(r-1-2*k, l)*c
    assert not any(rem)
    return h, g  # g in descending order for the REVERSED gamma polynomial

def disc(g):
    if len(g) == 3:
        a,b,c = g
        return b*b - 4*a*c
    a,b,c,d = g
    return b*b*c*c - 4*a*c**3 - 4*b**3*d - 27*a*a*d*d + 18*a*b*c*d

R, Q, S = ring("Q,S", sp.ZZ)
z = sp.Symbol("z")
for n, r in [(4,6), (4,7), (5,8)]:
    h0, g0 = dual(n, r, 2, 2)
    print("q=s=2:", (n,r), "H ascending", h0, "reversed gamma descending", g0,
          "discriminant", disc(g0), flush=True)
    _, g = dual(n, r, Q+2, S+2)
    assert [int(f.get((0,0), 0)) for f in g] == g0
    D = disc(g)
    neg = sum(c < 0 for c in D.values())
    print("D(Q+2,S+2):", (n,r), "degrees", D.degrees(), "nonzero coefficients",
          len(D), "negative coefficients", neg, "constant", D.get((0,0), 0), flush=True)
    if neg:
        # Order the fields q>=s via s=2+S, q=2+S+Q.
        ordered = R.zero
        for (i,j), c in D.items():
            ordered += c*(Q+S)**i*S**j
        print("ordered shift: negative coefficients", sum(c < 0 for c in ordered.values()),
              "of", len(ordered), flush=True)
        for m in [0,1,2,3]:
            # m=0 denotes fixed s=2; otherwise s=q^m. Variable z=q-2.
            u = sp.Poly(0 if m == 0 else (z+2)**m-2, z)
            f = sp.Poly(0,z)
            for (i,j), c in D.items():
                if m or j == 0:
                    f += sp.Poly.from_dict({(i,):int(c)}, z) * u**j
            if all(c >= 0 for c in f.all_coeffs()):
                print("slice", m, "strictly positive by shifted coefficients", flush=True)
            else:
                print("slice", m, "D at q=2:", f.eval(0), "roots in q-2>=0:",
                      f.intervals(inf=0, eps=sp.Rational(1,100)), flush=True)

fields = [(2,2),(2,3),(2,4),(2,16),(2,256),(2,2**32),
          (3,9),(3,81),(5,25),(7,49),(16,16),(16,256),(256,256)]
for n in range(6, 11):
    r = 2*n-2
    passed = 0
    for q,s in fields:
        h,g = dual(n,r,q,s)
        f = sp.Poly.from_list(g, z)
        assert all(c > 0 for c in g)
        real = sum(mult for _, mult in f.intervals())
        if real != f.degree():
            print("NONREAL:", (n,r,q,s), "reversed gamma", g, "H", h,
                  "real count", real, "discriminant", f.discriminant(), flush=True)
        else:
            passed += 1
    print("higher rank:", (n,r), "all gamma roots real and negative in",
          passed, "of", len(fields), "field pairs", flush=True)
```
