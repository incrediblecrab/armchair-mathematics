```python
from math import comb, log, exp
from functools import cache
from fractions import Fraction
import numpy as np
from sympy import Poly, Symbol

# Group lower flats by the cyclic complement in the rank-two dual.
def wt(F,s):
    return [(-1)**(s+1)*sum(F[max(0,i-s+1):i+1]) for i in range(len(F)+s-1)]
@cache
def B(j):
    if not j:return (1,)
    p=[0]*(j+1)
    for k in range(j):
        a=B(k);N=comb(j,k)*(-1)**(j-k+1)
        for i,b in enumerate(a):
            for v in range(i,i+j-k+1):p[v]+=N*b
    return tuple(p)
@cache
def cb(z,c):
    # F* for z coloops times a c-element circuit, of rank z+c-1
    r=z+c-1
    p=[0]*(r+1)
    for i in range(z+1):
        for j in list(range(c-1))+[c]:
            if i==z and j==c:continue
            k=i+j-(j==c)
            F=B(k) if j<c else cb(i,c)
            m=comb(z,i)*comb(c,j)*(-1)**(r-k+1)
            for u,v in enumerate(F):
                for w in range(u,u+r-k+1):p[w]+=m*v
    return tuple(p)
@cache
def base(n):
    r=n-2;h=[0]*r
    for a in range(3,n+1):
        for i,x in enumerate(wt(B(n-a),a-2)):h[i]+=comb(n,a)*x
    return tuple(h)
@cache
def delta(n,l):
    h=[0]*(n-2)
    for a in range(3,min(n,l+1)+1):
        N=(comb(l,a) if a<=l else 0)+comb(l,a-1)*(n-l)
        for i,x in enumerate(wt(B(n-a),a-2)):h[i]-=N*x
    for a in range(2,l+1):
        for i,x in enumerate(wt(cb(l-a,n-l),a-1)):h[i]+=comb(l,a)*x
    return tuple(h)
def partitions(n,lo=1):
    if not n:yield ();return
    for i in range(lo,n+1):
        for p in partitions(n-i,i):yield (i,)+p
def gamma(h):
    d=len(h)-1;g=[]
    for j in range(d//2+1):
        g.append(h[j]-sum(comb(d-2*i,j-i)*g[i] for i in range(j)))
    return g
def sign(g,f):
    p,q=f.as_integer_ratio()
    z=g[-1];pw=q
    for b in reversed(g[:-1]):
        z=z*p+b*pw;pw*=q
    return (z>0)-(z<0)
def verify(g):
    k=len(g)-1
    l=(log(g[0])-log(g[-1]))/k
    z=np.roots([exp(log(a)-log(g[0])+l*j) for j,a in reversed(list(enumerate(g)))])
    z=sorted(float(u.real*exp(l)) for u in z)
    signs=[(-1)**k]+[sign(g,(a+b)/2) for a,b in zip(z,z[1:])]+[1]
    if all(a*b==-1 for a,b in zip(signs,signs[1:])):return True
    p=Poly.from_list(g[::-1],Symbol("t"))
    return sum(m for _,m in p.intervals())==k

tested=0
for n in range(7,31):
    for ls in partitions(n):
        if len(ls)<3:continue
        h=list(base(n))
        for l in ls:
            if l>=2:
                for i,x in enumerate(delta(n,l)):h[i]+=x
        assert h==h[::-1]
        g=gamma(h);assert min(g)>0
        if not verify(g):print("COUNTEREXAMPLE corank two",ls,h,g);raise SystemExit
        tested+=1
print("exact root certificates for",tested,"corank-two partitions")
```
