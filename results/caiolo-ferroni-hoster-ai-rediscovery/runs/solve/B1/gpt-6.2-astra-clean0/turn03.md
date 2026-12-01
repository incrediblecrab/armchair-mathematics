```python
from math import comb
from functools import lru_cache
from fractions import Fraction
def C(n,k):return comb(n,k) if 0<=k<=n else 0
@lru_cache(None)
def Q(d,k,q):
    if k==0 or k==d:return 1
    if not 0<=k<=d:return 0
    return Q(d-1,k-1,q)+q**k*Q(d-1,k,q)

def projective(q,N,coal=True):
    @lru_cache(None)
    def f(d,n,S):
        if not S:return 1
        s=S[-1]
        return sum(Q(d,a,q)*C(n,s-a)*f(a,s-a,S[:-1]) for a in range(min(s,d)+1) if s-a<=n)
    c=q**6*C(N,4)
    return lambda S:f(6,N,S)+(c*(f(3,4,S[:-1])-f(3,4,S)) if coal and S and S[-1]==6 else 0)
def gam(r,f):
    hs=[f(tuple(i+1 for i in range(r-1) if s>>i&1)) for s in range(1<<(r-1))]
    for i in range(r-1):
        for s in range(len(hs)):
            if s>>i&1:hs[s]-=hs[s^(1<<i)]
    g=[0]*((r-1)//2+1)
    for s in range(1<<max(0,r-2)):
        if not (s&(s<<1)):g[s.bit_count()]+=hs[len(hs)-1-s]
    return g
def affine(q,m,project=False):
    if project:
        N1,N2,N3=[Q(6,i,q) for i in (1,2,3)];b=q**9;l=q+1;p=q*q+q+1;a=p;u=m*N2-b*a
    else:
        N1=q**4;N2=q**3*(q+1)*(q*q+1);N3=q*q*(q*q+1)*(q*q+q+1)
        b=m*q*q*(q*q+1);l=q;p=q*q;a=q*q+q;u=0
    A=N1*m+C(m,2); B=N1*C(m,2)+C(m,3)
    f={(1,):N1+m,(2,):N2+A,(3,):N3+B+u,(1,2):l*N2+2*A,
       (1,3):p*N3+b+3*B+(l+1)*u,(2,3):a*N3+p*b+3*B+(l+1)*u,
       (1,2,3):l*a*N3+2*p*b+6*B+3*l*u,():1}
    return f.__getitem__
def product(d1,f,d2,h):
    @lru_cache(None)
    def calc(S):
        parts=[((),(),0,0)]
        for s in S:
            parts=[(u+((i,) if i!=a and i<d1 else ()),v+((j,) if j!=b and j<d2 else ()),i,j)
                   for u,v,a,b in parts for i in range(max(a,s-d2),min(d1,s-b)+1) for j in [s-i]]
        return sum(f(u)*h(v) for u,v,_,_ in parts)
    return calc
import sympy as sp
x=sp.Symbol("x")
def chk(r,f):
    g=gam(r,f)
    d=sp.discriminant(sum(a*x**i for i,a in enumerate(g)),x)
    return int(sp.sign(d)),[round(float(Fraction(a,g[0])),8) for a in g]
for q in (2,11,101,512,10007):
    for N in (4,q**2,q**3):
        print('C',q,N,*chk(7,projective(q,N)))
    for m in ((q*q+1)//2,q*q+q+1,q**3):
        f=affine(q,m,m==q**3)
        p=product(4,f,4,f)
        print('2X',q,m,*chk(8,p))
        print('Tr',q,m,*chk(7,p))
```

