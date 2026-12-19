```python
from math import comb
from fractions import Fraction
import sympy as sp

def C(n, k):
    return comb(n, k) if 0 <= k <= n else 0

def grouped(ray, p):
    i, k, j, s, r = ((p*p, p, 2*p*p, p*p, 0) if ray == 1
                      else (p*p, p, 0, p*p, 2*p))
    row = [0, 0, 0]
    by_n, by_b = [0]*(p+1), [0]*(p+1)
    for n in range(p+1):  # marked x from k,r
        for v in range(max(0,n-k), min(n,r)+1):  # marked copies of r
            for ell in range(max(0,p-n-j), min(p-n,s)+1):  # marked copies of s
                dslots = s+r-v-ell
                marked = C(k,n-v)*C(r,v)*C(s,ell)*C(j,p-n-ell)
                for b in range(min(p,k+r-n)+1):  # unmarked z from k,r
                    groups = marked*C(k+r-n,b)*C(i,p-b)
                    for e in (-1,0,1):
                        count = groups*C(2*p-n-b,p+e-n)*C(dslots,p+e)
                        row[e+1] += count
                        if e == 0:
                            by_n[n] += count
                            by_b[b] += count
    assert sum(by_n) == sum(by_b) == row[1]
    if p > 2:
        for weights in (by_n,by_b):
            assert all((p-2)*u*weights[u] <= 3*(p+1-u)*weights[u-1]
                       for u in range(1,p+1))
        L,M,R = row
        h = Fraction(3,p-2)
        g = Fraction(p,p+1)*(1+h*h)
        assert Fraction(L*R,M*M) <= Fraction(p*p,p*p-1)*g*g
    return row

for ray in (1,2):
    strict = zero_endpoint = 0
    for p in range(1,17):
        L,M,R = grouped(ray,p)
        assert M*M > L*R, (ray,p,L,M,R)
        if p < 14:
            strict += 1
            zero_endpoint += L*R == 0
    print("ray, strict minors for 1..13, of which zero-endpoint:",ray,strict,zero_endpoint)

# Exact tail certificate. With h=3/(p-2), the switching bound gives
# LR/M^2 <= g^2/(1-p^-2). Prove g < 1-p^-2 for every p >= 14.
p = sp.symbols("p", positive=True)
g = p/(p+1)*(1+9/(p-2)**2)
gap = sp.cancel((1-1/p**2-g)*p**2*(p+1)*(p-2)**2)
assert sp.expand(gap - (p**3*(p-14)+7*p**2-4)) == 0
print("cleared tail gap:",gap)
```
