```python
from pathlib import Path
src = r'''
from math import comb
from functools import lru_cache
import itertools
from fractions import Fraction
import sympy as sp

def C(n,k):
    return comb(n,k) if 0<=k<=n else 0
@lru_cache(None)
def gauss(n,k,q):
    if k==0 or k==n: return 1
    if not 0<=k<=n: return 0
    return gauss(n-1,k-1,q)+q**k*gauss(n-1,k,q)

def projective(q,N):
    @lru_cache(None)
    def f(d,n,S):
        if not S:return 1
        s=S[-1]
        return sum(gauss(d,a,q)*C(n,s-a)*f(a,s-a,S[:-1]) for a in range(min(s,d)+1) if s-a<=n)
    c=q**6*C(N,4)
    return lambda S:f(6,N,S)+(c*(f(3,4,S[:-1])-f(3,4,S)) if S and S[-1]==6 else 0)

def affine(q,m):
    N1=q**4;N2=q**3*(q+1)*(q*q+1);N3=q*q*(q*q+1)*(q*q+q+1)
    A=N1*m+C(m,2); B=N1*C(m,2)+C(m,3); b=m*q*q*(q*q+1)
    f={(1,):N1+m,(2,):N2+A,(3,):N3+B,(1,2):q*N2+2*A,
       (1,3):q*q*N3+b+3*B,(2,3):(q*q+q)*N3+q*q*b+3*B,(1,2,3):q*(q*q+q)*N3+2*q*q*b+6*B,():1}
    return f.__getitem__

def gam(r,f):
    fs=[f(tuple(i+1 for i in range(r-1) if s>>i&1)) for s in range(1<<(r-1))]
    hs=fs[:]
    for i in range(r-1):
        for s in range(len(hs)):
            if (s>>i)&1:hs[s]-=hs[s^(1<<i)]
    g=[0]*((r-1)//2+1)
    for s in range(1<<max(0,r-2)):
        if not (s&(s<<1)):g[s.bit_count()]+=hs[len(fs)-1-s]
    return g

def poly(r,g):
    return [sum(a*C(r-1-2*i,j-i) for i,a in enumerate(g)) for j in range(r)]
def sign_disc(g):
    x=sp.symbols('x')
    return sp.sign(sp.discriminant(sum(a*x**i for i,a in enumerate(g)),x))
'''
Path("dualcalc.py").write_text(src)
from dualcalc import *
for q in (2,4,11,101,512,10007):
    for N in (4,q**2,q**3):
        g=gam(7,projective(q,N))
        print(q,N, sign_disc(g),[float(Fraction(a,g[0])) for a in g])
```
