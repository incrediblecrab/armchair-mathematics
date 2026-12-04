```python
from functools import cache
from math import comb, factorial
from fractions import Fraction
import sympy as sp

@cache
def C(n, k):
    return comb(n, k) if 0 <= k <= n else 0

fac = cache(factorial)
x = sp.Symbol("x")

def lc(a):
    support = [i for i, v in enumerate(a) if v]
    return (not support or len(support) == support[-1]-support[0]+1) and all(
        v*v >= a[i-1]*a[i+1] for i,v in enumerate(a[1:-1], 1))

# Test a finite-N Newton certificate, not just the limiting inequality.
# D is formal differentiation. Both 1+sD on ordinary coefficients
# and 1+sV, (Va)_j=j*a[j-1], preserve gapless log-concavity for s>=0.
polys = rows = triples = 0
signs = [0,0,0]
for N in range(1,7):
    A, I, D, W = 2*N, 3*N, 2*N, 4*N
    for d in range(W+1):
        L = W-d
        w = [C(D,m)*sum(C(2*N,j)*C(2*N,d-m-j)*C(L+j,2*N)
                        for j in range(2*N+1))
             for m in range(min(D,d)+1)]
        B = [v*fac(L+m)//fac(m) for m,v in enumerate(w)]
        phi = sp.Poly.from_list(B[::-1], gens=x)
        roots = phi.intervals()
        assert sum(mult for _,mult in roots) == phi.degree()
        assert all(hi <= 0 for (lo,hi),mult in roots)
        polys += 1
        for H in range(2,9*N+1):
            c = L-H
            gamma = [sum(wm*C(m+t,m)*C(L+m,H-t)
                         for m,wm in enumerate(w)) for t in range(H+1)]
            # f_t = [x^t] phi(D) sum_{r>=0} x^r/(r+c)!,
            # with reciprocal negative factorials interpreted as zero.
            f = [sum(Bm*fac(t+m)//(fac(t)*fac(t+m+c))
                     for m,Bm in enumerate(B) if t+m+c >= 0)
                 for t in range(H+1)]
            assert f == [fac(H-t)*y for t,y in enumerate(gamma)] and lc(f)
            g = f[::-1]
            for _ in range(A):
                g = [g[0]] + [g[j]+j*g[j-1] for j in range(1,H+1)]
            # bn_i = H! times the weight of i ineligible labels / C(H,i).
            bn = [(fac(I)//fac(I-i))*g[H-i] if i<=I else 0 for i in range(H+1)]
            bi = [C(I,i)*sum(C(A,s)*gamma[i+s] for s in range(min(A,H-i)+1))
                  for i in range(H+1)]
            assert all(b*C(H,i) == fac(H)*bi[i] for i,b in enumerate(bn))
            assert lc(bn)
            # e^V on bn is the ordinary binomial transform.
            newton = [sum(C(j,i)*bn[i] for i in range(j+1)) for j in range(H+1)]
            a = [sum(y*C(H-i,q) for i,y in enumerate(bi[:H-q+1]))
                 for q in range(H+1)]
            assert all(newton[H-q]*C(H,q) == fac(H)*y for q,y in enumerate(a))
            assert lc(newton)
            rows += 1
            if a[0]:
                signs[(c>0)-(c<0)+1] += 1
            triples += sum(bool(a[q-1]*a[q+1]) for q in range(1,H))
            if (N,d,H) == (2,3,5):
                print("full row:", [C(2*N,N)*y for y in a])
                print("Newton-normalized ratios:",
                      [str(Fraction(a[q]**2*q*(H-q),
                                    a[q-1]*a[q+1]*(q+1)*(H-q+1)))
                       for q in range(1,H)])
    print("operator certificate checked through N =", N, flush=True)
print("root certificates, rows, positive-endpoint triples:", polys, rows, triples)
print("nonempty rows by sign of W-d-H (-,0,+):", signs)
```
