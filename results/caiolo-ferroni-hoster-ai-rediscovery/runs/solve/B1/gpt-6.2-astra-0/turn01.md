```python
from pathlib import Path
src = '''
from functools import lru_cache
from itertools import combinations, product
from math import comb
import sympy as sp

def C(n,k):
    return comb(n,k) if 0<=k<=n else 0
@lru_cache(None)
def gauss(n,k,q):
    if k==0 or k==n: return 1
    if not 0<=k<=n: return 0
    return gauss(n-1,k-1,q)+q**k*gauss(n-1,k,q)

def subsets(s):
    for k in range(len(s)+1):
        yield from combinations(s,k)

@lru_cache(None)
def pb(q,d,n,S):
    if not S: return 1
    h=S[-1]
    return sum(gauss(d,a,q)*C(n,h-a)*pb(q,a,h-a,S[:-1]) for a in range(max(0,h-n),min(d,h)+1))
def proj(q,n):
    count=q**6*C(n,4)
    return lambda S: pb(q,6,n,S)+(count*(pb(q,3,4,S[:-1])-pb(q,3,4,S)) if S and S[-1]==6 else 0)
@lru_cache(None)
def patterns(r):
    pats=[]
    for T in subsets(tuple(range(1,r-1))):
        if any(b==a+1 for a,b in zip(T,T[1:])): continue
        S=tuple(i for i in range(1,r) if i not in T)
        pats.append((len(T),S))
    return pats
@lru_cache(None)
def transform(r):
    A=[{} for _ in range((r-1)//2+1)]
    for i,S in patterns(r):
        for U in subsets(S):
            A[i][U]=A[i].get(U,0)+(-1)**(len(S)-len(U))
    return A
def gamma(r,alpha):
    return [sum(c*alpha(S) for S,c in dic.items() if c) for dic in transform(r)]
def nonreal(g):
    g=g[:]
    while g and not g[-1]: g.pop()
    if len(g)<3: return False
    if len(g)==3: return g[1]**2<4*g[0]*g[2]
    if len(g)==4:
        a,b,c,d=g
        return b*b*c*c-4*a*c**3-4*b**3*d+18*a*b*c*d-27*a*a*d*d<0
    p=sp.Poly.from_list(g[::-1],sp.Symbol('x'))
    return p.sqf_part().count_roots(-sp.oo,sp.oo)<p.sqf_part().degree()
def aff(q,m):
    a=q**4
    b=q**3*(q+1)*(q*q+1)
    c=q*q*(q*q+1)*(q*q+q+1)
    s=m*q*q*(q*q+1)
    t=a*C(m,2)+C(m,3)
    v=a*m+C(m,2)
    return {():1,(1,):a+m,(2,):b+v,(3,):c+t,(1,2):q*b+2*v,(1,3):q*q*c+s+3*t,(2,3):(q*q+q)*c+s*q*q+3*t,(1,2,3):q*(q*q+q)*c+2*s*q*q+6*t}
@lru_cache(None)
def prodweights(r,s,S):
    if not S: return {((),()):1}
    W={}
    for A in product(*(range(max(0,i-s),min(r,i)+1) for i in S)):
        B=tuple(u-v for u,v in zip(S,A))
        if any(a>b for a,b in zip(A,A[1:])) or any(a>b for a,b in zip(B,B[1:])):continue
        key=(tuple(sorted(set(A)-{0,r})),tuple(sorted(set(B)-{0,s})))
        W[key]=W.get(key,0)+1
    return W
def multiply(r,f,s,g):
    @lru_cache(None)
    def h(S):
        return sum(c*f(A)*g(B) for (A,B),c in prodweights(r,s,S).items())
    return h
'''
Path("cfh_math1.py").write_text(src)
from cfh_math1 import *
for q in (2,3,5,11,101,512,10007):
    for n in (4,q**3):
        g=gamma(7,proj(q,n))
        print("projective",q,n, [round(x/g[0],4) for x in g],nonreal(g))
for q in (3,11,97,1009):
    f=aff(q,(q*q+1)//2).__getitem__
    h=multiply(4,f,4,f)
    for r in range(5,9):
        g=gamma(r,h);print("double",q,r,[round(x/g[0],4) for x in g],nonreal(g))
```

