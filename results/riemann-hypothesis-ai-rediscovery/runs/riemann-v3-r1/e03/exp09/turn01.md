```python
from fractions import Fraction as F
import math
import numpy as np
from scipy.integrate import quad
from scipy.special import digamma
from sympy import primerange

# Convolution in the scaled coordinate v = 20|u|:
# Integrate the two overlapping linear tents on intervals cut at their knots.
import sympy as S
w,v=S.symbols("w v", real=True)
def J(f,l,r):
    return S.integrate(f,(w,l,r))
inner=(J((1+w)*(1-v+w),v-1,0)+J((1-w)*(1-v+w),0,v)
       +J((1-w)*(1+v-w),v,1)).expand()
outer=J((1-w)*(1-v+w),v-1,1).factor()
print("20*b(v/20), v in [0,1],[1,2]:",inner,outer)
print("b(0), support radius:",inner.subs(v,0)/20,F(2,20))
print("prime coefficient after removing log(2):",F(1,30)/2)

def b(x):
    t=20*abs(x)
    return ((2/3-t*t+t**3/2) if t<1 else max(2-t,0)**3/6)/20
def kernel(x,pp):
    # Even part of b(u-x); omit the pole terms (annihilated after restriction).
    x=abs(x)
    h0=b(x)
    L=x+0.1
    y=math.exp(-L/2)
    A=h0*(digamma(0.25)-math.log(math.pi)+math.log((1+y)/(1-y))+2*math.atan(y))
    knots=sorted(set([0,L]+[t for k in range(-2,3) for t in (x+k/20,-x+k/20) if 0<t<L]))
    def fun(u):
        return math.exp(-u/2)*(2*h0-b(u-x)-b(u+x))/(-math.expm1(-2*u))
    A+=sum(quad(fun,l,r,epsabs=1e-14)[0] for l,r in zip(knots,knots[1:]))
    Q=-sum(a*(b(l-x)+b(l+x)) for l,a in pp if l<=L+1e-14)
    return A,Q

N=48
pp=[]
for p in primerange(2,math.ceil(N*math.exp(.1))+1):
    m=p
    while m<=N*math.exp(.1):
        pp.append((math.log(m),math.log(p)/math.sqrt(m)))
        m*=p
from functools import lru_cache
@lru_cache(None)
def reduced(q):
    return kernel(math.log(q.numerator/q.denominator),pp)
H=np.array([[reduced(F(max(i,j),min(i,j))) for j in range(1,N+1)] for i in range(1,N+1)])
V=np.zeros((N,N-1))
for k in range(2,N+1):
    V[0,k-2]=1/k
    V[k-1,k-2]=-1/math.sqrt(k)
A=V.T@H[:,:,0]@V
Q=V.T@H[:,:,1]@V
print("seed arch, primes, sum (exploratory):",A[0,0],Q[0,0],(A+Q)[0,0])
for n in (4,8,12,16,24,32,48):
    T=(A+Q)[:n-1,:n-1]
    d=np.sqrt(np.diag(T))
    print("k through",n,"least eigenvalue, diagonal-normalized least:",
          np.linalg.eigvalsh(T)[0],np.linalg.eigvalsh(T/d[:,None]/d[None,:])[0])
```
