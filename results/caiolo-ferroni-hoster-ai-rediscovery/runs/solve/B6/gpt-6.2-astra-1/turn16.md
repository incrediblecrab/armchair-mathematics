```python
from functools import cache
from math import comb
import mpmath as mp
import numpy as np
mp.mp.dps=160
@cache
def G(n,k,q):
    if k==0 or k==n:return 1
    if k<0 or k>n:return 0
    return G(n-1,k-1,q)+q**k*G(n-1,k,q)

def calc(n,q,lam,r):
    @cache
    def sp(i,j):
        if j==0:return mp.mpf(1)
        if j==1:return -mp.expm1(-lam*q**i)
        return 1-sum(G(j,d,q)*mp.exp(-lam*q**i*((q**j-q**d)//(q-1)))*sp(i,d) for d in range(j))
    @cache
    def rec(i):
        R=r-i; h=[mp.mpf((-1)**(R+1))]*R
        for j in range(1,R):
            m=(-1)**(j+1)*G(n-i,j,q)*sp(i,j)
            for k,a in enumerate(rec(i+j)):
                for t in range(k,k+j+1):h[t]+=m*a
        return h
    return rec(0),sp(0,n)
def margin(h):
    d=len(h)-1;g=[]
    h=[v/h[0] for v in h]
    for j in range(d//2+1):
        g.append(h[j]-sum(comb(d-2*i,j-i)*g[i] for i in range(j)))
    if min(g)<=0:return -2
    k=len(g)-1;l=-mp.log(g[-1])/k
    z=np.roots([float(mp.exp(mp.log(a)+l*j)) for j,a in reversed(list(enumerate(g)))])
    sep=min(abs(a-b)/max(abs(a),abs(b)) for i,a in enumerate(z) for b in z[:i])
    return float(-sep if any(abs(a.imag)>abs(a)*1e-6 for a in z) else sep)
best={}
for n in [7,9,12,16,19]:
 for q in [3,17,257]:
  for s in range(min(n-2,9)):
   for theta in ['0.1','0.5','2']:
    lam=mp.mpf(theta)/q**s
    if lam*(q**n-1)/(q-1)<5*n:continue
    for r in [n,n-2]:
     h,span=calc(n,q,lam,r)
     if not (1-mp.mpf('1e-9')<span<1+mp.mpf('1e-9')):continue
     m=margin(h)
     if r not in best or m<best[r][0]:best[r]=m,(n,q,s,theta)
     if m<0:print("annealed candidate",r,n,q,s,theta,span);raise SystemExit
print(best)
```
