```python
from math import comb
from fractions import Fraction as Q

def binom(n,k):
    return comb(n,k) if 0 <= k <= n else 0

# Write H(p)=a(1-p)+s*p+q*p*(1-p). Since B maps [0,1] into [0,1],
# H(1/4) in [-4,4/3], H(1/2) in [-2,2], H(3/4) in [-4/3,4/9].
# Quadratic extrapolation gives a=3H(1/4)-3H(1/2)+H(3/4) >= -58/3
# and s=H(1/4)-3H(1/2)+3H(3/4) >= -14.
# Endpoint derivatives give a,s <= 0. The half-point bounds q.
def polynomials():
    for a in range(-19,1):
        for s in range(-14,1):
            for q in range(-8-2*(a+s),9-2*(a+s)):
                b,c = s-a+q,-q
                coeff = (0,1-3*a,11*a-3*b,-8*a+11*b-3*c,-8*b+11*c,-8*c)
                d = 1+Q(15,8)*(a+Q(3,8)*b+Q(9,64)*c)
                yield (a,b,c),coeff,d

def counts(coeff,n):
    return [sum(v*binom(n-i,j-i) for i,v in enumerate(coeff)) for j in range(n+1)]

def valid(coeff,n):
    return all(0<=z<=comb(n,j) for j,z in enumerate(counts(coeff,n)))

ps = list(polynomials())
v12 = [(h,d) for h,c,d in ps if valid(c,12)]
print("n=12: feasible count, min, max:",len(v12),min(d for h,d in v12),max(d for h,d in v12))
print("extremizers:",[(h,d) for h,d in v12 if d in (min(v for _,v in v12),max(v for _,v in v12))])
large = [(h,c,d) for h,c,d in ps if d*d>5 and valid(c,80)]
# Degree elevation preserves layer-count feasibility, so binary search finds first feasible n.
def first(c):
    lo,hi=12,80
    while hi-lo>1:
        m=(lo+hi)//2
        if valid(c,m): hi=m
        else: lo=m
    return hi
results=sorted((first(c),h,d) for h,c,d in large)
print("total with slope squared > 5 and feasible at 80:", len(results))
print("first 20 by minimum dimension:",results[:20])
```

