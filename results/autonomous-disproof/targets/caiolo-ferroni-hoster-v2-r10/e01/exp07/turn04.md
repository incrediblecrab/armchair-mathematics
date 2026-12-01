```python
from itertools import accumulate
from math import comb
import sympy as S

m = S.symbols("m")
zero, one, M = (S.Poly(v, m, domain=S.ZZ) for v in (0, 1, m))
Z, U, H = [[one]], [[one]], [[one]]
G = {}

# Work directly in the incidence algebra aggregated by corank. Z[i,k]
# counts flats: the new coordinate starts a block, joins the zero block,
# or joins one of k nonzero blocks with m possible phases.
for i in range(1, 11):
    p = Z[-1]
    Z.append([(p[k-1] if k else zero) +
              ((1+k*M)*p[k] if k < i else zero) for k in range(i+1)])
    U.append([-sum((Z[i][j]*U[j][k] for j in range(k,i)), zero)
              for k in range(i)] + [one])
    h = [zero]*i
    for k in range(i):
        # Coefficients in x, ascending, of the sign-twisted reverse
        # of chi = mu*zeta^rev. U is the aggregated Mobius matrix.
        c = [(-1)**(i-k)*U[i][j]*Z[j][k] for j in range(i,k-1,-1)]
        assert sum(c, zero).is_zero
        reduced = [-v for v in accumulate(c[:-1])]
        for a,v in enumerate(reduced):
            for b,w in enumerate(H[k]):
                h[a+b] += v*w
    assert h == h[::-1]
    H.append(h)
    g = []
    for j in range((i-1)//2+1):
        g.append(h[j] - sum((g[k]*comb(i-1-2*k,j-k) for k in range(j)), zero))
    G[i] = g
    for a in range(i):
        assert h[a] == sum((v*comb(i-1-2*j,a-j) for j,v in enumerate(g)
                            if 0 <= a-j <= i-1-2*j), zero)

for r in range(1,8):
    g = G[r]
    assert all(min(p.all_coeffs()) > 0 for p in g)
    if len(g) == 3:
        D = g[1]**2 - 4*g[0]*g[2]
    elif len(g) == 4:
        a,b,c,d = g[::-1]
        D = b*b*c*c - 4*a*c**3 - 4*b**3*d - 27*a*a*d*d + 18*a*b*c*d
    else:
        print("r", r, "gamma constant/linear, all coefficients positive")
        continue
    print("r, disc degree, least ordinary m-coefficient:", r, D.degree(), min(D.all_coeffs()))
    assert min(D.all_coeffs()) > 0

for r, pts in [(8, [(0,1),(-5,128),(-5,16)]),
               (9, [(0,1),(-3,128),(-3,16),(-7,8)])]:
    g = G[r]
    d = len(g)-1
    print("r =", r, "gamma coefficient polynomials, ascending in z:",
          [S.factor(p.as_expr()) for p in g])
    margins = []
    for i, (a,b) in enumerate(pts):
        f = sum((p*(a**j*b**(d-j)) for j,p in enumerate(g)), zero)
        margins.append(min(((-1)**i*f).shift(1).all_coeffs()))
    margins.append(min(g[-1].shift(1).all_coeffs()))
    assert all(v > 0 for v in margins)
    print("uniform sign certificate minima, including leading coefficient:", margins)
    print("m=1,3 gamma ascending:", [[p.eval(q) for p in g] for q in (1,3)])
print("K9 H* ascending by direct kernel inversion:", [p.eval(1) for p in H[8]])
```
