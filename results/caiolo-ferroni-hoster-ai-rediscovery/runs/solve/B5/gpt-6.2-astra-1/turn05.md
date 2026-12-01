```python
# Glue projective geometries along a common projective flat. The arrangement
# is the union of the point sets of subspaces D + V_i in D + direct_sum V_i.
# A flat has type (t,c_1,...,c_m): common dimension t, exterior dimensions c_i.
# Its contraction is the same construction with complementary dimensions.
from functools import cache
from itertools import product
from math import comb
from time import monotonic
import random
from sympy import Poly, symbols
x=symbols('x')
@cache
def ga(n,k,q):
    return 1 if k==0 or k==n else ga(n-1,k-1,q)+q**k*ga(n-1,k,q)
@cache
def H(s,A,Q):
    r=s+sum(A)
    if r==0:return (1,)
    p=[0]*r+[(-1)**r]
    for t in range(s+1):
        for C in product(*(range(v+1) for v in A)):
            d=t+sum(C)
            if not d:continue
            cnt=ga(s,t,Q[0])
            for a,c,q in zip(A,C,Q):
                cnt*=ga(a,c,q)*q**((s-t)*c)
            h=H(s-t,tuple(a-c for a,c in zip(A,C)),Q)
            u=cnt*(-1)**(d+1)
            for k,v in enumerate(h):
                for i in range(d+1):p[k+i]+=u*v
    assert p[-1]==0 and p[:-1]==p[-2::-1]
    return tuple(p[:-1])
def gamma(h):
    d=len(h)-1;a=list(h[:d//2+1])
    for i in range(len(a)):
        for j in range(i+1,len(a)):a[j]-=a[i]*comb(d-2*i,j-i)
    return a
def real(g):
    if len(g)<3:return True
    if len(g)==3:return g[1]**2>=4*g[0]*g[2]
    p=Poly.from_list(g[::-1],x)
    return all(t.count_roots(-float('inf'),0)==t.degree() for t,e in p.sqf_list()[1])
start=monotonic();tests=0;bad=None;tight=(1,None)
random.seed(725)
for _ in range(9500):
    m=random.choice([2,2,2,3,3,4])
    s=random.choice([1,1,1,2,3,4,5])
    A=tuple(random.choices(range(1,6),k=m))
    if s+sum(A)>14 or s+sum(A)<5:continue
    primes=[2,3,5,11,101,1009,100003]
    Q=tuple(random.choices(primes,k=m)) if s==1 else (random.choice(primes),)*m
    h=H(s,A,Q);g=gamma(h);tests+=1
    if len(g)==3:
        t=1-4*g[0]*g[2]/g[1]**2
        if t<tight[0]:tight=(t,(s,A,Q,g))
    if not real(g):bad=(s,A,Q,h,g);break
    if monotonic()-start>190:break
print("Projective amalgams",tests,"failure",bad,"tightest quadratic",tight)
```

