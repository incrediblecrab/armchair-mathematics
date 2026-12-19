```python
from math import comb, factorial
from fractions import Fraction

# Test the stronger inequality: the 03-row is still log-concave after
# dividing coefficient q by C(H,q). Check an operator factorization that
# could explain this for every even N in the proposed family.
def check(N):
    H, delta = N, N*N
    A, B, C, D, E, F = N, delta, delta, N**3, N**3, delta
    k1, k2 = delta//2, D+E-delta
    P, W = A+B+C-k1, E+F
    Q, w = P-A, W-delta
    ell = w-H

    e = [comb(E,i) for i in range(delta+1)]
    f = [comb(F,i)*comb(k2+i,i) for i in range(delta+1)]
    b = [sum(e[v-i]*f[i] for i in range(v+1)) for v in range(delta+1)]
    weight = [comb(D,g)*b[delta-g] for g in range(delta+1)]
    poly = [weight[g]*comb(w+g,g) for g in range(delta+1)]
    if N <= 4:
        import sympy as sp
        x = sp.Symbol("x")
        p = sp.Poly.from_list(poly[::-1], gens=x)
        count = sum(k*r.count_roots(-sp.oo, 0) for r,k in p.sqf_list()[1])
        assert count == delta
        print("N", N, "negative roots of weight polynomial, with multiplicity:", count)

    # Direct table extraction: m residual turn-0 nontwos, d of them
    # ineligible. The opportunity count is U=H-d.
    S = [sum(weight[g]*comb(w+g,H-m)*comb(m+g,m)
             for g in range(delta+1)) for m in range(H+1)]
    hist = [comb(Q,d)*sum(comb(A,m-d)*S[m] for m in range(d,H+1))
            for d in range(H+1)]
    a = [comb(B,k1)*sum(hist[d]*comb(H-d,q) for d in range(H-q+1))
         for q in range(H+1)]

    # Independent factorization of (H-m)! S[m] as poly(T_+) z,
    # T_+ z[m]=(m+1)z[m+1], z[m] proportional to 1/(ell+m)!.
    z = [1]*(H+delta+1)
    for m in range(H+delta-1,-1,-1):
        z[m] = (ell+m+1)*z[m+1]
    h = []
    for m in range(H+1):
        rising, total = 1, 0
        for g,pg in enumerate(poly):
            total += pg*rising*z[m+g]
            rising *= m+g+1
        val, rem = divmod(total,z[H])
        assert rem == 0 and val == factorial(H-m)*S[m]
        h.append(val)

    def lc(y):
        return all(y[i]**2 >= y[i-1]*y[i+1] for i in range(1,len(y)-1))

    assert lc(h)
    # T_- z[d]=(H-d)z[d+1]. Apply (I+T_-)^A, then a falling factorial.
    for _ in range(A):
        h = [h[d]+(H-d)*h[d+1] for d in range(H)] + [h[H]]
        assert lc(h)
    falling = 1
    for d in range(H+1):
        h[d] *= falling
        falling *= Q-d
        assert h[d]*comb(H,d) == factorial(H)*hist[d]
    assert lc(h)
    h.reverse()
    norm = [sum(comb(H-q,t)*h[q+t] for t in range(H-q+1))
            for q in range(H+1)]
    for q in range(H+1):
        assert norm[q]*comb(H,q)*comb(B,k1) == factorial(H)*a[q]

    margin,q = min((Fraction(norm[q]**2,norm[q-1]*norm[q+1])-1,q)
                   for q in range(1,H))
    print("N", N, "tested", H-1, "min normalized curvature excess:",
          f"[{(10**8*margin)//1}, {(10**8*margin)//1+1}) / 10^8",
          "at q", q, flush=True)
    if N == 2:
        print("N=2 exact coefficients", a, "normalized excess", margin)
    assert margin >= 0

for N in range(2,26,2):
    check(N)
```
