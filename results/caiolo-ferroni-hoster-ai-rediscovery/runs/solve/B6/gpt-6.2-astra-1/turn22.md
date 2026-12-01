```python
from math import comb,log,exp,prod
from functools import cache
import numpy as np
@cache
def G(n,k,q):
    if k==0 or k==n:return 1
    if k<0 or k>n:return 0
    return G(n-1,k-1,q)+q**k*G(n-1,k,q)

@cache
def geom(n,r,q):
    if r==0:return (1,), (1,)
    f=[0]*(r+1);h=[0]*r
    for j in range(r):
        m=(-1)**(r-j+1)*G(n,j,q)
        for i,a in enumerate(geom(j,j,q)[0]):
            v=a*m
            for k in range(i,i+r-j):h[k]+=v
            f[i+r-j]+=v
    for i,a in enumerate(h):f[i]+=a
    return tuple(f),tuple(h)

def gamma(h):
    d=len(h)-1;g=[]
    for j in range(d//2+1):
        g.append(h[j]-sum(comb(d-2*i,j-i)*g[i] for i in range(j)))
    return g
def margin(g):
    if min(g)<=0:return -2
    k=len(g)-1;l=(log(g[0])-log(g[-1]))/k
    z=np.roots([exp(log(a)-log(g[0])+l*j) for j,a in reversed(list(enumerate(g)))])
    sep=min(abs(a-b)/max(abs(a),abs(b)) for i,a in enumerate(z) for b in z[:i])
    return float(-sep if any(abs(a.imag)>abs(a)*1e-6 for a in z) else sep)

def data(r,q,n,s):
    H=geom(n,r,q)[1]
    normal=geom(r-1,r-1,q)[0]; total=G(n,r-1,q)
    hs=geom(s,r-1,q)[0]; c=G(s,r-1,q)
    diff=[v-c*w for v,w in zip(hs,normal)]
    return gamma(H),gamma(diff),total,c

def check(r,q,n,s,full=False):
    a,d,T,C=data(r,q,n,s)
    if full:
        g=[x*C+y*T for x,y in zip(a,d)]
    else:
        N=q**(max(s,n-s)*(min(s,n-s)-(s-r+2)+1))
        g=[x+N*y for x,y in zip(a,d)]
    return margin(g)
best={};rel=[]
for r in range(5,25):
 for q in [2,3,7,17,257,2**20]:
  for s in [r,r+1,r+3,r+8,2*r]:
   for n in {2*s,2*s+5,2*s-(r-2),2*s-r//2}:
    m=check(r,q,n,s)
    if r not in best or m<best[r][0]:best[r]=(m,(q,n,s))
    if m<0:print("MRD candidate",r,q,n,s,m);raise SystemExit
    if len(rel)<18:
        m=check(r,q,n,s,True)
        if m<0:rel.append((r,q,n,s,m))
print("MRD best",best,"full",rel)
```

