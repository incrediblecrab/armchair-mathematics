```python
from math import comb,log,exp
from functools import cache
import numpy as np

def C(n,k):
    return comb(n,k) if 0<=k<=n else 0
def term(f,s):
    return [(-1)**(s+1)*sum(f[max(0,i-s+1):i+1]) for i in range(len(f)+s-1)]
@cache
def B(j):
    if not j:return (1,)
    p=[0]*(j+1)
    for k in range(j):
        m=comb(j,k)*(-1)**(j-k+1)
        for t,b in enumerate(B(k)):
            for u in range(t,t+j-k+1):p[u]+=m*b
    return tuple(p)
@cache
def circ(z,c):
    r=z+c-1
    p=[0]*(r+1)
    for i in range(z+1):
        for j in [*range(c-1),c]:
            if (i,j)==(z,c):continue
            k=i+j-(j==c)
            m=comb(z,i)*comb(c,j)*(-1)**(r-k+1)
            for t,b in enumerate(B(k) if j<c else circ(i,c)):
                for u in range(t,t+r-k+1):p[u]+=m*b
    return tuple(p)
def add(p,m,v):
    for i,a in enumerate(v):p[i]+=m*a
def gamma(h):
    d=len(h)-1;g=[]
    assert h==h[::-1]
    for j in range(d//2+1):
        g.append(h[j]-sum(comb(d-2*i,j-i)*g[i] for i in range(j)))
    return g
@cache
def data(n,l):
    h=[0]*(n-3)
    if l==0:
        for a in range(4,n+1):add(h,comb(n,a),term(B(n-a),a-3))
    else:
        for a in range(4,l+2):
            add(h,-C(l,a)-C(l,a-1)*(n-l),term(B(n-a),a-3))
        for a in range(3,l+1):add(h,C(l,a),term(circ(l-a,n-l),a-2))
    return gamma(h)
def sign(p,x):
    a,b=x.as_integer_ratio();y=p[-1];pw=b
    for v in reversed(p[:-1]):y=y*a+v*pw;pw*=b
    return (y>0)-(y<0)
def common(ps):
    d=len(ps[0])-1
    left=[-float("inf")]*(d-1);right=[0.]*(d-1)
    for p in ps:
        if min(p)<=0:return False
        l=(log(p[0])-log(p[-1]))/d
        z=np.roots([exp(log(a)-log(p[0])+l*j) for j,a in reversed(list(enumerate(p)))])
        rs=sorted(float(u.real*exp(l)) for u in z)
        left=list(map(max,left,rs[:-1]));right=list(map(min,right,rs[1:]))
    if any(x>=y for x,y in zip(left,right)):return False
    ts=[(x+y)/2 for x,y in zip(left,right)]
    return all(sign(p,x)==(-1)**(d-i-1) for p in ps for i,x in enumerate(ts))

passed=[];failed=[]
for n in range(8,43):
    bad=[]
    for l in range(2,n-1):
        base=[a+b for a,b in zip(data(n,0),data(n,l))]
        ps=[base]
        for j in range(3,min(l,n-l+1)+1):
            # Each remaining line of size j consumes C(j,2) unused pairs,
            # and at least C(j-1,2) pairs outside the longest line.
            # Use a SINGLE common budget (test both valid relaxations).
            b=C(j,2);T=C(n,2)-C(l,2)
            ps.append([x*b+T*y for x,y in zip(base,data(n,j))])
        if not common(ps):
            ps=[base]
            for j in range(3,min(l,n-l+1)+1):
                b=C(j-1,2);T=C(n-l,2)
                ps.append([x*b+T*y for x,y in zip(base,data(n,j))])
            if not common(ps):bad.append(l)
    if bad:failed.append((n,bad))
    else:passed.append(n)
print("exact common-sign certificates, all longest line sizes:",passed)
print("inconclusive relaxations:",failed)
```
