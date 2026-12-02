```python
from math import comb
from sympy.polys.rings import ring
import sympy as s

def family(r, q, m):
    # F is the dual right augmented polynomial (Props. 4.6–4.7).
    # All coefficient lists use ascending powers of x.
    B = {(0, 0): 1}
    for k in range(1, r + 1):
        for j in range(k + 1):
            B[k, j] = B.get((k-1, j-1), 0) + q**j * B.get((k-1, j), 0)
    F = {("P", 0): [1]}
    G = {}
    for k in range(1, r + 1):
        for typ in ("P", "T", "C"):
            if typ == "C" and k < 2:
                continue
            f, h = [0]*(k+1), [0]*k
            for j in range(k):
                if typ == "P":
                    counts = {"P": B[k, j]}
                elif typ == "T":
                    counts = {"P": B.get((k-1, j), 0),
                              "T": B.get((k-1, j-1), 0)}
                else:
                    c = B.get((k-2, j-2), 0)
                    counts = {"P": B[k, j]-c, "C": c,
                              "T": m*q**(2*(j-1))*B.get((k-2, j-1), 0) if j else 0}
                d = k - j
                for a, count in counts.items():
                    if not count:
                        continue
                    w = (-1)**(d+1) * count
                    for i, v in enumerate(F[a, j]):
                        v = w*v
                        for l in range(d):
                            f[i+l] += v
                            h[i+l] += v
                        f[i+d] += v
            F[typ, k] = f
            if typ == "C":
                assert h == h[::-1]
                g = []
                for i in range((k-1)//2+1):
                    g.append(h[i] - sum(g[a]*comb(k-1-2*a, i-a) for a in range(i)))
                G[k] = g
    return G

R, Q = ring("q", s.ZZ)
q = Q.as_expr()
m = s.Symbol("m", real=True)
A = family(6, Q, 0)[6]
B = [v-u for u, v in zip(A, family(6, Q, 1)[6])]
assert family(6, Q, 2)[6] == [u+2*v for u,v in zip(A,B)]
print("rank 6 gamma coefficients: (m^0, m^1) by ascending gamma degree")
for u,v in zip(A,B):
    print(s.factor(u.as_expr()), ";", s.factor(v.as_expr()))
ds = [A[1]**2-4*A[0]*A[2],
      2*A[1]*B[1]-4*(A[0]*B[2]+B[0]*A[2]),
      B[1]**2-4*B[0]*B[2]]
print("discriminant by ascending power of m:")
for d in ds:
    print(s.factor(d.as_expr()))
    shifted = s.Poly(d.as_expr().subs(q,q+2),q)
    print("  degree, min coefficient in q-2 basis:", shifted.degree(), min(shifted.all_coeffs()))
print("q=2 gamma intercept, slope:", family(6,2,0)[6],
      [v-u for u,v in zip(family(6,2,0)[6],family(6,2,1)[6])])
for n in (2,3,4,5,7,8,9,16,31,128,1024):
    D = sum(d.as_expr().subs(q,n)*m**i for i,d in enumerate(ds))
    print("q =",n,"; m >= 0 with negative discriminant:",
          s.solve_univariate_inequality(D < 0,m,relational=False).intersect(s.Interval(0,s.oo)))
```
