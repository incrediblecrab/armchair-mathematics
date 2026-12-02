```python
from math import comb
from itertools import accumulate
import sympy as S

m = S.symbols("m")

def from_kernel(R, q):
    # Z[i,k] counts corank-k flats in the upper interval of a corank-i flat.
    # A new coordinate is a new block, joins the zero block, or joins one
    # of k existing nonzero blocks with one of q phases.
    Z, U, H, gamma = [[1]], [[1]], [[1]], {}
    for i in range(1, R+1):
        p = Z[-1]
        Z.append([(p[k-1] if k else 0) +
                  ((1+k*q)*p[k] if k < i else 0) for k in range(i+1)])
        U.append([-sum(Z[i][j]*U[j][k] for j in range(k,i))
                  for k in range(i)] + [1])
        h = [0]*i
        for k in range(i):
            # ((mu*zeta^rev)^rev)^sgn aggregated from corank i to k.
            c = [(-1)**(i-k)*U[i][j]*Z[j][k] for j in range(i,k-1,-1)]
            assert sum(c) == 0
            reduced = [-t for t in accumulate(c[:-1])]
            for a, v in enumerate(reduced):
                for b, w in enumerate(H[k]):
                    h[a+b] += v*w
        H.append(h)
        assert h == h[::-1]
        g = []
        for j in range((i-1)//2+1):
            g.append(h[j] - sum(g[k]*comb(i-1-2*k,j-k) for k in range(j)))
        gamma[i] = g
    return H, gamma

samples = {q: from_kernel(12, q) for q in range(1, 13)}
assert samples[1][1][8] == [40320, 2055688, 10985234, 7418160]
assert samples[3][1][9] == [608608000, 39008812256, 286033909668,
                             349961718200, 38825987200]
print("K9 H* ascending from kernel inversion:", samples[1][0][8])

def symbolic(r):
    # The previously established bound in m is r-1.
    cols = list(zip(*(samples[q][1][r] for q in range(1,r+1))))
    polys = [S.Poly(S.interpolate(list(enumerate(col,1)),m),m) for col in cols]
    assert [int(f.eval(12)) for f in polys] == samples[12][1][r]
    return polys

for r in range(1,7):
    G = symbolic(r)
    mins = [min(f.all_coeffs()) for f in G]
    assert min(mins) > 0
    if len(G) == 3:
        D = G[1]**2 - 4*G[0]*G[2]
        print("r, gamma coefficient minima in m, quadratic disc degree/min:",
              r, mins, D.degree(), min(D.all_coeffs()))
        assert min(D.all_coeffs()) > 0
    else:
        print("r, gamma coefficient minima in m:", r, mins)

for r, pts in [(8, [(0,1),(-5,128),(-5,16)]),
               (9, [(0,1),(-3,128),(-3,16),(-7,8)])]:
    G = symbolic(r)
    d = len(G)-1
    print("r =",r," gamma coefficients in m, factored:",
          [S.factor(f.as_expr()) for f in G])
    cert = []
    for i, (a,b) in enumerate(pts):
        f = sum((g*(a**j*b**(d-j)) for j,g in enumerate(G)), S.Poly(0,m))
        signed = ((-1)**i*f).shift(1)
        cert.append(min(signed.all_coeffs()))
    cert.append(min(G[-1].shift(1).all_coeffs()))
    assert min(cert) > 0
    print("sign-adjusted minima in m-1, incl. leading coefficient:", cert)
```
