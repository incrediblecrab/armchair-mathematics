```python
from functools import cache
from itertools import product
from math import comb
from fractions import Fraction

@cache
def Q(n,k,q):
    if not 0 <= k <= n: return 0
    if k == 0: return 1
    return Q(n-1,k-1,q) + q**k*Q(n-1,k,q)

def acc(out,f,m,w):
    for i,c in enumerate(f):
        for j in range(m):
            out[i+j] += w*c

# F=B^{-1}, B_uv=(-1)^d [d+1]_x. Bottom-row inversion uses
# lower-flat counts in a fixed upper flat, not regularity above a flat.
@cache
def F(a,j,q):
    r=a+j
    if r==0: return (1,)
    out=[0]*(r+1)
    for i,k in product(range(a+1),range(j+1)):
        d=r-i-k
        if d:
            acc(out,F(i,k,q),d+1,(-1)**(d+1)*Q(a,i,q)*comb(j,k))
    return tuple(out)

def gamma(f):
    assert len(f)==6 and f==f[::-1]
    A=f[0]; B=f[1]-5*A
    return A,B,f[2]-10*A-3*B

@cache
def cols(q):
    ans=[]
    for j in range(6):
        out=[0]*6
        for a in range(6-j):
            d=6-a-j
            acc(out,F(a,j,q),d,(-1)**(d+1)*Q(6,a,q))
        ans.append(gamma(out))
    return tuple(ans)

def G0(q,n):
    weights=[comb(n,j) for j in range(6)]
    return tuple(sum(w*c for w,c in zip(weights,row)) for row in zip(*cols(q)))

@cache
def change(s):
    out=[0]*6
    for j in range(5):
        d=5-j
        acc(out,F(0,j,2),d+1,(-1)**(d+1)*comb(s,j))
    return gamma([x-comb(s,5)*y for x,y in zip(out,F(0,5,2))])

def add(g,h,b):
    return tuple(x+b*y for x,y in zip(g,h))

def P(g,h):
    a,b,c=g; u,v,w=h
    return b*v-2*(a*w+c*u)

def minimum(q,p,s):
    g=G0(q,p*s); v=change(s); L=p**5
    k=P(v,v); h=P(g,v)
    bs={0,L}
    if k>0 and 0 < -h < k*L:
        m=(-h)//k
        bs.update((m,m+1))
    return min((P(f,f),b,f) for b in bs for f in [add(g,v,b)])

print("q=2,p=7,s=6: G0, delta, (Dmin,b,Gb)",
      G0(2,42),change(6),minimum(2,7,6),flush=True)

qs=(2,3,4,5,7,8,9,11,16,23,49,101,256,1009,65537)
ps=(7,11,13,17,19,23,29,31,43,61,97,127,257,1009,65537)
best=near=None
counts=[0,0,0]
for q,p in product(qs,ps):
    ss=range(6,p+1) if p<=127 else sorted({6,7,11,p//8,p//4,p//2,p-1,p})
    for s in ss:
        d,b,g=minimum(q,p,s)
        counts[0 if b==0 else 1 if b==p**5 else 2]+=1
        key=(d,q,p,s,b,g)
        if best is None or key<best: best=key
        ratio=Fraction(d,g[1]**2)
        if near is None or ratio<near[0]: near=(ratio,key)
print("left/right/interior minima",counts,"minimum",best,
      "closest by D/B^2 at minimizing b",near,flush=True)

# Exact polynomial certificate, not extrapolation. For u=q-2,
# v=p-s, w=s-6, degree bounds of each discriminant polar are
# (30,10,20): each projective flag has q-degree <=15 and a proper
# flat uses <=5 paving elements. p^5*change(s) obeys the same bounds.
# D(lambda*p^5) is a quadratic in Bernstein form on [0,1].
import numpy as np
tab=np.empty((31,11,21,3),dtype=object)
for u,v,w in product(range(31),range(11),range(21)):
    q=2+u; s=6+w; p=s+v
    l=G0(q,p*s); r=add(l,change(s),p**5)
    tab[u,v,w,:]=P(l,l),P(l,r),P(r,r)
for axis in range(3):
    dst=np.moveaxis(tab,axis,0)
    src=dst.copy()
    for i in range(len(dst)):
        dst[i]=src[0]
        if len(src)>1: src=src[1:]-src[:-1]
for i,name in enumerate(("left","mixed","right")):
    t=tab[:,:,:,i]
    neg=np.argwhere(t<0)
    print(name,"constant",t[0,0,0],"positive",np.count_nonzero(t>0),
          "negative",len(neg),"first negative coefficients",
          [(tuple(map(int,idx)),t[tuple(idx)]) for idx in neg[:4]],flush=True)
```
