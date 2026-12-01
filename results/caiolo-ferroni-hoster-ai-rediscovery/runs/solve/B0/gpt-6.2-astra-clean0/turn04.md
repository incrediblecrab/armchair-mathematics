```python
from math import comb,log,exp,prod
from functools import lru_cache as cache
from itertools import product
import numpy as np
from collections import defaultdict
import sympy as sp
@cache(None)
def st(n,k):
    if k==0 or k>n:return int(n==0 and k==0)
    return st(n-1,k-1)+k*st(n-1,k)
def H(r,upper):
    if not r:return (1,)
    p=[0]*(r+2);p[r]=(-1)**r
    for d,c,h in upper:
        if not c:continue
        v=c*(-1)**(d+1)
        for j,b in enumerate(h):
            p[j]+=v*b;p[j+1]-=v*b
            p[j+d+1]-=v*b
            if j+d+2<len(p):p[j+d+2]+=v*b
    # Above used a second difference for each [d+1]h? The first two terms
    # cancel in a prefix sum: use ordinary range additions instead.
    return rec(r,upper)
def rec(r,upper):
    p=[0]*(r+2)
    for d,c,h in upper:
        v=c*(-1)**(d+1)
        for j,b in enumerate(h):p[j]+=v*b;p[j+d+1]-=v*b
    for i in range(1,r+1):p[i]+=p[i-1]
    p[r]+=(-1)**r
    assert p[r]==0 and p[:r]==p[:r][::-1]
    return tuple(p[:r])
def gam(h):
    d=len(h)-1;g=[]
    for j in range(d//2+1):g.append(h[j]-sum(v*comb(d-2*i,j-i) for i,v in enumerate(g)))
    return g
closest=(1,None);tests=0
def check(h,name):
    global tests,closest
    g=gam(h);d=len(g)-1
    if d<2:return
    tests+=1
    a=(log(g[0])-log(g[-1]))/d
    rt=np.roots([exp(log(v)+i*a-log(g[0])) for i,v in reversed(list(enumerate(g)))])
    if max(abs(rt.imag)/(1e-100+abs(rt.real)))>1e-5:
        t=sp.Symbol("t"); f=sp.Poly.from_list(g[::-1],t)
        if sum(m for _,m in f.intervals())<d:
            print("EXACT HIT",name,h,g,flush=True);raise SystemExit
    z=sorted(abs(rt))
    cl=min(v/u-1 for u,v in zip(z,z[1:]))
    if cl<closest[0]:closest=(cl,name)
@cache(None)
def nosingle(n,b,inactive):
    return sum((-1)**i*comb(inactive,i)*st(n-i,b-i) for i in range(min(b,inactive)+1))
def dowling(R,g):
    @cache(None)
    def f(r,j):
        if not r:return (1,)
        upper=[]
        for b in range(r):
            # no zero block
            for k in range(min(b,r-j)+1):
                c=comb(r-j,k)*nosingle(r-k,b-k,r-j-k)*g**(r-b)
                if c:upper.append((r-b,c,f(b,b-k)))
            # nonempty zero block
            c=sum((j if s==1 else comb(r,s))*st(r-s,b)*g**(r-s-b) for s in range(1,r-b+1))
            if c:upper.append((r-b,c,f(b,b)))
        return rec(r,upper)
    for r in range(5,R+1):
        for j in range(r+1):check(f(r,j),('Dowling',r,j,g))
    return f(R,R)
print("partition rank 4:",dowling(4,1),flush=True)
for g in [2,3,7,30,300,10**5]:dowling(21,g)
print("Dowling done",tests,closest,flush=True)
# Connected vertex partitions of complete multipartite graphs.
@cache(None)
def mixed(a,b):
    if not a:return int(b==0)
    if b<=0 or 2*b>sum(a) or len(a)==1:return 0
    # add block containing a fixed vertex of first color
    v=0
    for s in product(*(range(1+x) for x in (a[0]-1,)+a[1:])):
        if not any(s[1:]):continue
        rem=tuple(x-z-int(i==0) for i,(x,z) in enumerate(zip(a,s)))
        c=prod(comb(x-int(i==0),z) for i,(x,z) in enumerate(zip(a,s)))
        v+=c*mixed(tuple(sorted(x for x in rem if x)),b-1)
    return v
# handle universal vertices in bulk: partitions of vertices not designated
# as remaining singletons into blocks, no block contained in one part.
# Partition of selected nontrivial-part vertices and universal clique:
# inclusion-exclusion via exponential generating function.
@cache(None)
def mix2(a,p,b):
    if b<0:return 0
    if not a:return st(p,b)
    # IE for blocks monochromatic on color a[0], including singletons:
    n=a[0]
    return sum(comb(n,s)*st(s,k)*(-1)**k*mix2(a[1:],p+n-s,b-k)
               for s in range(n+1) for k in range(min(b,s)+1))
@cache(None)
def multipart(a,p):
    r=sum(a)+p-1
    if r<=0:return (1,)
    assert all(x>1 for x in a)
    cnt=defaultdict(int)
    for ss in product(*(range(n+1) for n in a)):
        rem=tuple(n-k for n,k in zip(a,ss) if n-k)
        v=prod(comb(n,k) for n,k in zip(a,ss))
        small=tuple(sorted(k for k in ss if k>1)); ones=ss.count(1)
        for b in range(sum(rem)+p+1):
            t=sum(ss)+b
            if t==r+1:continue
            u=mix2(rem,p,b)
            if u:cnt[small,ones+b]+=v*u
    return rec(r,[(r+1-sum(s)-k,v,multipart(s,k)) for (s,k),v in cnt.items()])
for a in [(),(2,),(4,),(12,),(5,5),(10,4),(12,10),(2,2,2,2),(3,3,4),(4,4,4)]:
    for p in range(0,20 if len(a)<=1 else 8):
        if (len(a)<2 and not p) or sum(a)+p<6:continue
        check(multipart(tuple(sorted(a)),p),('graph',a,p))
print('done',tests,closest)
```
