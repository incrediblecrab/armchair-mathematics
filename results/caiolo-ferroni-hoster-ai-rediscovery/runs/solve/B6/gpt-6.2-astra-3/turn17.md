```python
from math import comb,log,exp
from functools import lru_cache as memo
from mpmath import mp
import numpy as np,time
@memo(None)
def Q(n,k,q):
    if k==0 or k==n:return 1
    return Q(n-1,k-1,q)+q**k*Q(n-1,k,q)
def go():
    st=time.monotonic();ncheck=0;best=(1e10,None)
    for r in [5,6,7,8,10,12,16,20,24]:
        for q in [2,3,8,64,1024,2**20]:
            mp.dps=70+int(r*r*log(q))
            for k in range(min(r-2,10)):
                for scale in [.1,.5,1,3,10]:
                    p=mp.mpf(scale)*mp.mpf(q)**(-k)
                    if p>=1:continue
                    log0=mp.log1p(-p)
                    F=[[mp.mpf(1)]]
                    for j in range(1,r+1):
                        aug=int(j<r);A=[mp.mpf(0)]*(j+aug+1)
                        for i in range(j):
                            d=j-i
                            ps=sum((-1)**v*Q(d,v,q)*q**comb(v,2)*mp.exp(log0*(q**j-q**(j-v))//1/(q-1))
                                   for v in []) if False else sum(
                                   (-1)**v*Q(d,v,q)*q**comb(v,2)*mp.exp(log0*((q**j-q**(j-v))//(q-1)))
                                   for v in range(d+1))
                            m=(-1)**(d+1)*Q(j,i,q)*ps
                            for a,b in enumerate(F[i]):
                                A[a]+=m*b;A[a+d+aug]-=m*b
                        for i in range(1,len(A)):A[i]+=A[i-1]
                        F.append(A[:-1])
                    h=F[-1];g=[]
                    for i in range((r-1)//2+1):
                        g.append(h[i]-sum(v*comb(r-1-2*j,i-j) for j,v in enumerate(g)))
                    if min(g)<=0:continue
                    s=(mp.log(g[0])-mp.log(g[-1]))/(len(g)-1)
                    logs=[mp.log(v)+s*i for i,v in enumerate(g)]
                    rr=np.sort_complex(np.roots([float(mp.exp(z-max(logs))) for z in logs[::-1]]))
                    ncheck+=1
                    if max(abs(rr.imag)/abs(rr))>1.e-7:
                        print("candidate expected polynomial (not a witness)",r,q,k,scale,rr);return
                    gap=min(abs(rr[1:]/rr[:-1]-1))
                    if gap<best[0]:best=gap,(r,q,k,scale)
                    if time.monotonic()-st>170:print(ncheck,best);return
    print(ncheck,best)
go()
```
