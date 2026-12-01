```python
from math import comb
from time import monotonic
import sympy as s
from sympy.polys.rings import ring

# t=1/q. Dividing H*_r by q^binom(r,2) turns the strict kernel
# into prod_{i=1}^{d-1}(x-t^i) and the subspace multiplicity into [r d]_t.
T, t = ring("t", s.ZZ)
u, z = s.symbols("t z")
one, zero = T.one, T.zero
H, K, row = [[one]], [None, [one]], [one]
start = monotonic()

def boundaries(p):
    # Positive-root Descartes test after t=y/(2+2y), mapping to (0,1/2).
    a = [int(c) for c in reversed(p.all_coeffs())]
    n = len(a)-1
    endpoint0 = a[0]
    endpoint1 = sum(c << (n-i) for i,c in enumerate(a))
    if all(c >= 0 for c in a) or all(c <= 0 for c in a):
        v = 0
    else:
        b = [0]*(n+1)
        for i,c in enumerate(a):
            if c:
                v0 = c << (n-i)
                for j in range(n-i+1):
                    b[i+j] += v0*comb(n-i,j)
        signs = [v > 0 for v in b if v]
        v = sum(i != j for i,j in zip(signs,signs[1:]))
    roots = [] if v == 0 else p.intervals(inf=0, sup=s.Rational(1,2))
    return n, v, roots, (endpoint0 > 0)-(endpoint0 < 0), (endpoint1 > 0)-(endpoint1 < 0)

for r in range(1,12):
    row = [one] + [row[d-1]+t**d*row[d] for d in range(1,r)] + [one]
    if r > 1:
        a, b = K[-1], t**(r-1)
        K.append([-b*a[0]] + [a[i-1]-b*a[i] for i in range(1,len(a))] + [a[-1]])
    h = [zero]*r
    for d in range(1,r+1):
        for i,c in enumerate(K[d]):
            for j,b in enumerate(H[r-d]):
                h[i+j] = h[i+j] + row[d]*c*b
    H.append(h)
    assert h == h[::-1] and h[0] == one
    if r < 5:
        continue
    rem, gamma = h[:], []
    for k in range((r-1)//2+1):
        c = rem[k]
        for j in range(r-2*k):
            rem[k+j] = rem[k+j] - comb(r-1-2*k,j)*c
        # Coefficients of q^-binom(r,2) Gamma_r(q*z).
        assert all(i >= k for (i,) in c)
        g = T.from_dict({(i-k,): v for (i,),v in c.items()})
        assert g.get((0,),0) == comb(r-1-k,k)
        gamma.append(g.as_expr())
    assert not any(rem)
    p = s.Poly.from_list(gamma[::-1],z,domain="ZZ[t]")
    lc = s.Poly(gamma[-1],u,domain=s.ZZ)
    disc = s.Poly(p.discriminant(),u,domain=s.ZZ)
    data = boundaries(lc), boundaries(disc)
    print("r",r,"lead,disc (degree,Descartes variations,isolated roots,sign at 0,sign at 1/2):",
          data,flush=True)
    if r == 5:
        print("normalized rank-5 gamma ascending:",gamma,flush=True)
        print("rank-5 discriminant ascending:",disc.all_coeffs()[::-1],flush=True)
    if any(v[2] or min(v[3:]) <= 0 for v in data):
        print("inspect boundary at rank",r,flush=True)
        break
    if monotonic()-start > 140:
        break
```
