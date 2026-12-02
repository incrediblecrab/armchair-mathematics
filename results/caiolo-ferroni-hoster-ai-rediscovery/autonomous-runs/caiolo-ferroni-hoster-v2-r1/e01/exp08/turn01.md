```python
from fractions import Fraction as F
from math import comb
from sympy import Poly, ZZ, symbols
from sympy.polys.rings import ring

R, u, v = ring("u,v", ZZ)

def gaussian(n, t):
    rows = [[t**0]]
    for a in range(1, n + 1):
        p = rows[-1]
        rows.append([t**0] + [p[i] + t**(a-i)*p[i-1] for i in range(1, a)] + [t**0])
    return rows

U, V = gaussian(3, u), gaussian(5, v)
C = {}
for a in range(4):
    for b in range(6):
        h = [R.one] + [R.zero] * max(0, a+b-1)
        for i in range(a+1):
            for j in range(b+1):
                d = a+b-i-j
                if d >= 2:
                    w = U[a][i]*V[b][j]
                    for k, c in enumerate(C[i,j]):
                        wc = w*c
                        for l in range(1, d):
                            h[k+l] += wc
        C[a,b] = h

def evaluate(p, U0, V0):
    return sum(int(c)*U0**i*V0**j for (i,j), c in p.items())

def bernstein_bounds(p):
    # Bernstein coefficients on the entire admissible box [0,1/2]^2.
    m = max(i for i,j in p)
    n = max(j for i,j in p)
    t = [[F(int(p.get((i,j), 0)), 2**(i+j)) for j in range(n+1)] for i in range(m+1)]
    a = [[sum(F(comb(k,i), comb(m,i))*t[i][j] for i in range(k+1))
          for j in range(n+1)] for k in range(m+1)]
    beta = [sum(F(comb(l,j), comb(n,j))*a[k][j] for j in range(l+1))
            for k in range(m+1) for l in range(n+1)]
    return (m,n), min(beta), max(beta)

# Independent check from Defs. 2.4, 2.8, 3.1: on an interval of
# dimensions (i,j), the twisted reverse kernel is the product of
# (q^k*x-1) for k<i and (s^k*x-1) for k<j, starting at k=0.
def from_definitions(q, s):
    x = symbols("x")
    X, one = Poly(x, x, domain=ZZ), Poly(1, x, domain=ZZ)
    A, B = gaussian(3,q), gaussian(5,s)
    K, H = {}, {(0,0): one}
    for a in range(4):
        for b in range(6):
            if a+b == 0:
                continue
            p = one
            for t, n in [(q,a), (s,b)]:
                for k in range(n):
                    p *= t**k*X-1
            K[a,b] = p.exquo(X-1)
            H[a,b] = sum(A[a][i]*B[b][j]*K[i,j]*H[a-i,b-j]
                         for i in range(a+1) for j in range(b+1) if i+j)
    return H

checks = {(q,s): from_definitions(q,s) for q,s in [(2,3),(3,2)]}
for b in (4,5):
    h = C[3,b]
    n = len(h)-1
    residual = h.copy()
    gamma = []
    for k in range(n//2+1):
        g = residual[k]
        gamma.append(g)
        for j in range(n-2*k+1):
            residual[k+j] -= comb(n-2*k,j)*g
    assert not any(residual) and gamma[0] == R.one
    _, A, B, T = gamma
    D = A**2*B**2 - 4*B**3 - 4*A**3*T - 27*T**2 + 18*A*B*T
    print("b =", b, flush=True)
    for name,p in zip(("gamma1","gamma2","gamma3","discriminant"), [A,B,T,D]):
        print(name, "terms", len(p), "negative coefficients", sum(c<0 for c in p.values()),
              "bidegree and exact Bernstein bounds", bernstein_bounds(p))
    for U0,V0 in [(F(0),F(0)),(F(0),F(1,2)),(F(1,2),F(0)),(F(1,2),F(1,2))]:
        print("corner", (str(U0),str(V0)), "gamma", [str(evaluate(g,U0,V0)) for g in gamma],
              "disc", str(evaluate(D,U0,V0)))
    for (q,s),H in checks.items():
        scale = q**3*s**comb(b,2)
        coeffs = [scale*evaluate(c,F(1,q),F(1,s)) for c in h]
        assert coeffs == [H[3,b].nth(k) for k in range(n+1)]
        print("q,s", (q,s), "H* coefficients ascending", list(map(int,coeffs)),
              "normalized disc", str(evaluate(D,F(1,q),F(1,s))), flush=True)
```
