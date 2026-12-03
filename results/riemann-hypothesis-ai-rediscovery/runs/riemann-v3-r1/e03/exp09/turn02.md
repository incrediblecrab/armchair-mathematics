```python
import math
from bisect import bisect_left, bisect_right
from functools import lru_cache
import numpy as np
from scipy.special import digamma, zeta
from sympy import primerange

# With E(u)=exp(-lambda*abs(u)), E''=lambda^2 E-2 lambda delta.
# b''''=400 sum_j c_j delta_(j/20), c=(1,-4,6,-4,1).
# Hence E*b=2 b/lambda + 2 b''/lambda^3 + (E*b'''')/lambda^4.
# This removes the quadrature singularity and gives a summable error bound.
def b(x):
    v=20*abs(x)
    return ((2/3-v*v+v**3/2) if v<1 else max(2-v,0)**3/6)/20

def b2(x):
    v=20*abs(x)
    return 20*((3*v-2) if v<1 else max(2-v,0))

N=192
M=8192
lam=2*np.arange(M)+0.5
inv4=lam**-4
S3=zeta(3,0.25)/8
C=digamma(0.25)-math.log(math.pi)
def S4(d):
    if d==0:
        return zeta(4,0.25)/16
    n=min(M,1+int(23/d))
    return np.dot(inv4[:n],np.exp((-d)*lam[:n]))

pp=[]
for p in primerange(2,math.ceil(N*math.exp(.1))+1):
    m=p
    while m<=N*math.exp(.1):
        pp.append((math.log(m),math.log(p)/math.sqrt(m)))
        m*=p
pp.sort()
logs=[t for t,w in pp]
@lru_cache(None)
def kernel(i,j):
    x=math.log(i/j)
    a=C*b(x)-2*S3*b2(x)-400*math.fsum(
        c*S4(abs(x-k/20)) for k,c in zip(range(-2,3),(1,-4,6,-4,1)))
    p=-math.fsum(w*b(x-t) for t,w in pp[bisect_left(logs,x-.1):bisect_right(logs,x+.1)])
    return a,p

H=np.empty((N,N,2))
for i in range(1,N+1):
    for j in range(1,i+1):
        g=math.gcd(i,j)
        H[j-1,i-1]=H[i-1,j-1]=kernel(i//g,j//g)
k=np.arange(2,N+1)
v=1/k
w=-np.sqrt(v)
T=np.stack([Z[0,0]*np.outer(v,v)+np.outer(v,w*Z[0,1:])+
            np.outer(w*Z[1:,0],v)+Z[1:,1:]*np.outer(w,w)
            for Z in H.transpose(2,0,1)])
print("seed arch and prime:",T[:,0,0])
T=T.sum(axis=0)
print("Exploratory least eigenvalue and least unpivoted LDL pivot:")
for n in (16,32,48,64,80,96,128,160,192):
    t=T[:n-1,:n-1]
    ev=np.linalg.eigvalsh(t)[0]
    piv=min(np.diag(np.linalg.cholesky(t))**2) if ev>0 else None
    print(n,ev,piv)
```
