```python
from math import comb
from fractions import Fraction as F

def C(n,k):
    return comb(n,k) if 0 <= k <= n else 0

def translate(c,x,y):
    # Coefficients of B(x+y*t).
    return [sum(c[j]*C(j,k)*x**(j-k)*y**k for j in range(k,6)) for k in range(6)]

def min_energy(total,slots):
    u,r=divmod(abs(total),slots)
    return (slots-r)*u*u+r*(u+1)**2

def test(c,n):
    if any(not (0<=sum(c[i]*C(n-i,j-i) for i in range(6))<=C(n,j)) for j in range(n+1)):
        return False
    # Biased Parseval. At p=r/s, E_p[partial_S f] is an integer / s^(5-|S|).
    # At each level its signed sum is B^(k)(p)/k!, so balance those integers
    # across C(n,k) slots to minimize their sum of squares.
    for p in (F(1,2),F(1,3),F(2,3),F(1,4),F(3,4),F(1,5),F(2,5),F(3,5),F(4,5),F(3,8)):
        s=p.denominator
        b=translate(c,p,1)
        w=[F(0)]
        for k in range(1,6):
            scale=s**(5-k)
            t=b[k]*scale
            assert t.denominator==1
            w.append((p*(1-p))**k*min_energy(t.numerator,C(n,k))/scale**2)
        slack=b[0]*(1-b[0])-sum(w)
        if slack<0:
            return False
        # The square of an integer-valued mixed difference dominates its
        # absolute value; distribute all spare Parseval mass to level five
        # to upper bound the corresponding factorial moment.
        for k in range(1,6):
            moment=sum(C(j,k)*w[j] for j in range(k,6))+C(5,k)*slack
            if moment < (p*(1-p))**k*abs(b[k]):
                return False
            if p==F(1,2) and k==1 and moment < F(n,64):
                return False  # use only relevant inputs; each influence >=1/16
    return True

for a in range(-19,1):
    for h in range(-14,1):
        for q in range(-8-2*(a+h),9-2*(a+h)):
            b,c=h-a+q,-q
            poly=(0,1-3*a,11*a-3*b,-8*a+11*b-3*c,-8*b+11*c,-8*c)
            d=1+F(15,8)*(a+F(3,8)*b+F(9,64)*c)
            if d*d<=5 or any(not 0<=sum(poly[i]*C(80-i,j-i) for i in range(6))<=C(80,j) for j in range(81)):
                continue
            ns=[n for n in range(13,81) if test(poly,n)]
            print((a,b,c),d, (min(ns),max(ns)) if ns else "excluded")
```
