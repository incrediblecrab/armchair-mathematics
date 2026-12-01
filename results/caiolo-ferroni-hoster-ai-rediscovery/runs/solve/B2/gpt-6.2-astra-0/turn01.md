```python
from itertools import combinations, product
from functools import lru_cache
from math import comb
import sympy as sp

x = sp.Symbol("x")

def gamma(r, alpha):
    beta = [alpha(tuple(i+1 for i in range(r-1) if m>>i&1)) for m in range(1<<(r-1))]
    for i in range(r-1):
        for m in range(1<<(r-1)):
            if m>>i&1: beta[m] -= beta[m^(1<<i)]
    return [sum(beta[(1<<(r-1))-1-m] for m in range(1<<max(0,r-2))
                if not (m & (m<<1)) and m.bit_count()==k) for k in range((r-1)//2+1)]

@lru_cache(None)
def gauss(n,k,q):
    if k<0 or k>n: return 0
    if k==0 or k==n: return 1
    return gauss(n-1,k-1,q)+q**k*gauss(n-1,k,q)

def projective_alpha(q,n,N):
    @lru_cache(None)
    def a(n,N,S):
        if not S: return 1
        k=S[-1]
        return sum(gauss(n,i,q)*comb(N,k-i)*a(i,k-i,S[:-1]) for i in range(max(0,k-N),min(n,k)+1))
    return lambda S:a(n,N,tuple(S))

def BCEL(q,N):
    b = q**6*comb(N,4)
    ambient, block = projective_alpha(q,6,N), projective_alpha(q,3,4)
    return lambda S:ambient(S) + (b*(block(S[:-1])-block(S)) if S and S[-1]==6 else 0)

def affine(q,m):
    p=q**4
    l=q**3*(q**3+q**2+q+1)
    h=q**2*(q**2+1)*(q**2+q+1)
    z=p*comb(m,2)+comb(m,3)
    v=p*m+comb(m,2)
    s=m*q**2*(q**2+1)
    return {():1,(1,):p+m,(2,):l+v,(3,):h+z,(1,2):q*l+2*v,(1,3):q*q*h+s+3*z,
            (2,3):(q*q+q)*h+s*q*q+3*z,(1,2,3):q*(q*q+q)*h+2*s*q*q+6*z}.__getitem__

def discrimin(g):
    if len(g)==3: return g[1]**2-4*g[0]*g[2]
    if len(g)==4:
        a,b,c,d=g
        return b*b*c*c-4*a*c**3-4*b**3*d+18*a*b*c*d-27*a*a*d*d
    return sp.discriminant(sum(a*x**i for i,a in enumerate(g)),x)

for q in [2,3,8,31,97,512]:
    for N in [4,q**3]:
        g=gamma(7,BCEL(q,N))
        print("projective",q,N,"disc sign",sp.sign(discrimin(g)),"normalized gamma",[float(j/g[0]) for j in g])
```

