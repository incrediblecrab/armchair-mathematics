```python
from fractions import Fraction as Q
from itertools import combinations
from math import prod, sqrt

# A flag with successive block sizes d has random labels given by the
# block minima of a uniform ordering of its ground set. Normalize by
# the probability of a completely decreasing chain on this flag.
def rank5(s):
    def seg(i,j):
        return prod((Q(s[k],s[k]-s[i]) for k in range(i+1,j+1)),start=Q(1))
    u,v,w=(seg(i,5) for i in (1,2,3))
    return u+v+w-3, seg(1,3)*w-u-w+1

for n in range(5,25):
    lo=0;hi=float("inf")
    for s in combinations(range(2,n),3):
        v=(0,1,*s,n)
        b,c=rank5(v);D=sqrt(float(b*b-4*c))
        L=2/(float(b)+D);U=(float(b)+D)/(2*float(c))
        if L>lo:lo=L;low=v
        if U<hi:hi=U;up=v
    print(n,round(lo,6),round(hi,6),low,up)
    if lo>hi:break
```

