```python
from fractions import Fraction
from functools import cache
from math import factorial, prod
from sympy import Matrix, eye

K = 5

@cache
def moment(n):
    # P_{n+1,1}(1,t) modulo t^6, directly from (8.1).
    c = [1] + [0] * K
    for h in range(1, n + 1):
        for k in range(K, 0, -1):
            c[k] = h * c[k] + (n + 1 - h) * c[k-1]
        c[0] *= h
    return tuple(c)

def mul(x, y):
    return [sum(x[h] * y[k-h] for h in range(k+1)) for k in range(K+1)]

def unit_det(M):
    r = len(M)
    result = [1] + [0] * K
    for d in range(r):
        pivot = M[d][d]
        assert pivot[0] == 1
        result = mul(result, pivot)
        for i in range(d+1, r):
            f = M[i][d][:]
            for k in range(1, K+1):
                f[k] -= sum(pivot[h] * f[k-h] for h in range(1, k+1))
            for j in range(d+1, r):
                delta = mul(f, M[d][j])
                M[i][j] = [x-y for x, y in zip(M[i][j], delta)]
    return result

harmonic = [Fraction(0)]
for n in range(1, 155):
    harmonic.append(harmonic[-1] + Fraction(1, n))

for r in (6, 10, 14):
    for s in (8, 32, 128):
        H = [Matrix(r, r, lambda i, j: moment(s+i+j)[k]) for k in range(K+1)]
        A = H[0]
        F0 = prod(factorial(j) * factorial(s+j) for j in range(r))
        assert A.det(method="bareiss") == F0
        inv = A.inv(method="DM")
        B = [inv * Hk for Hk in H]
        assert B[0] == eye(r)
        M = [[[Fraction(int(x.p), int(x.q)) for x in (Bk[i,j] for Bk in B)]
              for j in range(r)] for i in range(r)]
        q = unit_det(M)
        assert q[1] == sum((2*j+s+1)*harmonic[s+j] - s for j in range(r))
        raw = [F0*v for v in q]
        assert all(v.denominator == 1 for v in raw)
        c = [v.numerator for v in raw]
        D = r*(s+r-1)
        signs = "".join("+" if v > 0 else "-" if v < 0 else "0" for v in c[1:])
        print(f"r={r} s={s} D={D} signs(k=1..5)={signs}", flush=True)
        if all(v > 0 for v in c):
            print("  floors of successive coefficient ratios:",
                  [c[k] // c[k-1] for k in range(1, K+1)])
        if (r, s) == (6, 8):
            print("  exact F(0):", F0, " exact [t^5]F:", c[5])
        for k in range(1, K+1):
            if c[k] < 0:
                print("  COUNTEREXAMPLE I=", tuple(range(r)),
                      "J=", tuple(range(s, s+r)),
                      "exponents(a,b)=", (D-k, k), "coefficient=", c[k], flush=True)
```
