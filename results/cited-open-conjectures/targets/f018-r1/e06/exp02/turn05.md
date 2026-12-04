```python
from functools import cache
from fractions import Fraction
from math import comb, factorial, gcd

@cache
def C(n, k):
    return comb(n, k) if 0 <= k <= n else 0

def fall(n, k):
    return factorial(k)*C(n,k)

# Remove C(2N,N) C(4N,2N) and multiply by (4N)_{d} (falling).
# The resulting row has polynomial entries in N of degree <= 2d+H:
# the kernel weight has degree <= 2d, and selecting H labels adds <= H.
def polynomial_row(N, d, H):
    weights = [
        C(2*N,m)*sum(C(2*N,j)*C(2*N,d-m-j) *
                     fall(2*N,d-j)*fall(4*N-d+j,j)
                     for j in range(d-m+1))
        for m in range(d+1)]
    gamma = [sum(w*C(m+t,m)*C(4*N-d+m,H-t)
                 for m,w in enumerate(weights)) for t in range(H+1)]
    by_i = [C(3*N,i)*sum(C(2*N,t-i)*gamma[t] for t in range(i,H+1))
            for i in range(H+1)]
    return [sum(by_i[i]*C(H-i,q) for i in range(H-q+1)) for q in range(H+1)]

def predicted(d, H):
    # Coefficients of d! H! F(z).
    return [sum(C(d,u)*C(H,u)*2**u*8**(d-u) *
                sum(C(u,i)*5**(u-i)*2**i *
                    C(H-u,q-i)*9**(H-u-q+i)*6**(q-i)
                    for i in range(max(0,q-H+u),min(q,u)+1))
                for u in range(min(d,H)+1)) for q in range(H+1)]

profiles = coefficients = 0
for d in range(9):
    for H in range(2,13):
        deg = 2*d+H
        start = max(1,d,H)
        rows = [polynomial_row(start+i,d,H) for i in range(deg+2)]
        f = predicted(d,H)
        for q in range(H+1):
            col = [r[q] for r in rows]
            for _ in range(deg):
                col = [y-x for x,y in zip(col,col[1:])]
            assert col[0] == col[1]
            # Dividing the polynomial by (4N)_{d} removes leading factor 4^d;
            # the claimed asymptotic coefficient after removing the two
            # central binomials is 2^{-d} [z^q]F.
            assert col[0]*factorial(d)*factorial(H) == factorial(deg)*2**d*f[q]
            coefficients += 1
        profiles += 1
print("exact leading profiles, individual coefficient identities:", profiles, coefficients)
d,H = 3,5
f = predicted(d,H)
g = gcd(*f)
print("(3,5) primitive limiting row:", [v//g for v in f])
print("absolute leading coefficients after division by the central binomials:",
      [str(Fraction(v,2**d*factorial(d)*factorial(H))) for v in f])
print("limiting interior ratios:",
      [str(Fraction(f[q]**2,f[q-1]*f[q+1])) for q in range(1,H)])
```
