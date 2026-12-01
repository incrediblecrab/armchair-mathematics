```python
src = r'''
from functools import lru_cache
from collections import Counter
from math import comb
from itertools import product
cache=lru_cache(None)
def B(r):return ('B',r)
def U(r,n):return B(r) if r==n or r<2 else ('U',r,n)
def P(r,q):return B(r) if r<2 else ('P',r,q)
def A(r,q):return B(r) if r<2 else ('A',r,q)
def X(*zs):
    ts=[]; b=0
    for z in zs:
        for t in (z[2] if z[0]=='X' else [z]):
            if t[0]=='B':b+=t[1]
            else:ts.append(t)
    if b:ts.append(B(b))
    if len(ts)<2:return ts[0] if ts else B(0)
    return ('X',sum(t[1] for t in ts),tuple(sorted(ts)))
def T(z,r):
    if r==z[1]:return z
    if r<2:return B(r)
    if z[0]=='B':return U(r,z[1])
    if z[0]=='U':return U(r,z[2])
    if z[0]=='T':return T(z[2],r)
    return ('T',r,z)
def J(c,arms,q):
    arms=tuple(sorted(a for a in arms if a))
    if len(arms)<=1:return P(c+sum(arms),q)
    if not c:return X(*(P(a,q) for a in arms))
    return ('J',c+sum(arms),c,arms,q)
def C(z,q,vertex=True):
    if z[1]==0:return B(int(vertex))
    if vertex and (z[1]==1 or z[0]=='P' and z[2]==q):return P(z[1]+1,q)
    return ('C',z[1]+1,z,q,vertex)
@cache
def qb(r,k,q):
    if not 0<=k<=r:return 0
    k=min(k,r-k)
    u=v=1
    for i in range(k):
        u*=q**(r-i)-1;v*=q**(i+1)-1
    return u//v
@cache
def cuts(z,k):
    op,r=z[:2]
    if k==0:return ((B(0),1),)
    if k==r:return ((z,1),)
    if not 0<k<r:return ()
    if op=='B':return ((B(k),comb(r,k)),)
    if op=='U':return ((B(k),comb(z[2],k)),)
    if op=='P':return ((P(k,z[2]),qb(r,k,z[2])),)
    if op=='A':
        q=z[2];return ((A(k,q),q**(r-k)*qb(r-1,k-1,q)),)
    if op=='T':return cuts(z[2],k)
    s=Counter()
    if op=='X':
        t=z[2][-1]; u=X(*z[2][:-1])
        for i in range(max(0,k-t[1]),min(k,u[1])+1):
            for a,m in cuts(u,i):
                for b,n in cuts(t,k-i):s[X(a,b)]+=m*n
    elif op=='J':
        c,arms,q=z[2:]
        for t in range(min(c,k)+1):
            for js in product(*(range(min(a,k-t)+1) for a in arms)):
                if sum(js)!=k-t:continue
                n=qb(c,t,q)*q**((c-t)*sum(js))
                for a,i in zip(arms,js):n*=qb(a,i,q)
                s[J(t,js,q)]+=n
    elif op=='C':
        u,q,v=z[2:]
        for a,m in cuts(u,k):s[a]+=m*q**k
        if k>1 or v:
            for a,m in cuts(u,k-1):s[C(a,q,v)]+=m
    else:raise ValueError(op)
    return tuple(s.items())
@cache
def FH(z):
    r=z[1]
    if not r:return (1,),(1,)
    f=[0]*(r+1);h=[0]*r
    for k in range(r):
        d=r-k; row=[0]*(k+1)
        for a,m in cuts(z,k):
            for j,c in enumerate(FH(a)[0]):row[j]+=m*c
        sign=(-1)**(d+1)
        for j,c in enumerate(row):
            w=c*sign
            for i in range(d):h[i+j]+=w
            for i in range(d+1):f[i+j]+=w
    assert h==h[::-1] and f==f[::-1]
    return tuple(f),tuple(h)
def gamma(p):
    d=len(p)-1;g=[]
    for j in range(d//2+1):
        g.append(p[j]-sum(c*comb(d-2*i,j-i) for i,c in enumerate(g)))
    return tuple(g)
def clear():
    cuts.cache_clear();FH.cache_clear()
'''
import zlib,base64
print(base64.b85encode(zlib.compress(src.encode(),9)).decode())
exec(src)
for z in [U(3,4),P(6,2),J(2,[1,2,2],3),C(B(4),2,False)]:
    print(z,FH(z)[1],gamma(FH(z)[1]))
```
