```python
from functools import lru_cache as C
from math import comb,factorial
from collections import Counter
import numpy as np, sympy as sp, random,time
def G(r,q=1): return ('g',r,q if r>=2 else 1)
def A(r,q): return ('a',r,q) if r>=2 else G(r)
def D(r,m): return ('d',r,m) if r>=2 else G(r)
def T(M,r):
    if r==M[1]:return M
    if r<2:return G(r)
    return ('t',r,M[2] if M[0]=='t' else M)
def P(*ms):
    ms=[s for m in ms for s in (m[2] if m[0]=='p' else [m]) if s[1]]
    b=sum(s[1] for s in ms if s[0]=='g' and s[2]==1)
    ms=[s for s in ms if s[0]!='g' or s[2]!=1]
    if b:ms.append(G(b))
    if not ms:return G(0)
    if len(ms)==1:return ms[0]
    return ('p',sum(s[1] for s in ms),tuple(sorted(ms)))
@C(None)
def qb(n,k,q):
    if k==0 or k==n:return 1
    return qb(n-1,k-1,q)+q**k*qb(n-1,k,q)
@C(None)
def parts(n,k=1):
    if not n:return ((),)
    return tuple((i,)+l for i in range(k,n+1) for l in parts(n-i,i))
@C(None)
def subs(M):
    t,r,o=M
    if t=='g':return {G(k,o):qb(r,k,o) for k in range(r+1)}
    if t=='a':return {G(0):1,**{A(k,o):qb(r-1,k-1,o)*o**(r-k) for k in range(1,r+1)}}
    if t=='t':return {M:1,**{m:c for m,c in subs(o).items() if m[1]<r}}
    out=Counter()
    if t=='p':
        for a,u in subs(o[0]).items():
            for b,v in subs(P(*o[1:])).items():out[P(a,b)]+=u*v
    elif t=='d':
        for z in range(r+1):
            for b in parts(r-z):
                c=factorial(r)//factorial(z)
                for i in b:c//=factorial(i)
                for j in Counter(b).values():c//=factorial(j)
                out[P(D(z,o),*(D(s-1,1) for s in b))]+=c*o**(r-z-len(b))
    return dict(out)
@C(None)
def term(d,s):
    return [(-1)**(d-1+i)*comb(d-s-i,i) for i in range((d-s)//2+1)]
@C(None)
def gam(M):
    r=M[1]
    if not r:return (1,),(1,)
    A=[[0]*(k//2+1) for k in range(r)]
    for m,c in subs(M).items():
        k=m[1]
        if k<r:
            for j,h in enumerate(gam(m)[1]):A[k][j]+=c*h
    out=[]
    for s in [1,0]:
        g=[0]*((r-s)//2+1)
        for k,a in enumerate(A):
            for i,v in enumerate(term(r-k,s)):
                for j,u in enumerate(a):g[i+j]+=u*v
        out.append(tuple(g))
    return tuple(out)
def sample(r,h):
    if r<=1:return G(r)
    if not h or random.random()<.30:
        q=random.choice([2,4,11,101,1009])
        k=random.randrange(4)
        return G(r,q) if k==0 else A(r,q) if k==1 else D(r,random.choice([1,3,101])) if k==2 and r<=7 else T(G(r+random.randrange(0,20)),r)
    if random.random()<.5:
        return T(sample(r+random.randrange(1,4),h-1),r)
    a=random.randint(1,r-1)
    return P(sample(a,h-1),sample(r-a,h-1))
def check(M):
    g=gam(M)[0]
    if len(g)<3:return 1
    if len(g)==3:return float((g[1]**2-4*g[0]*g[2])/g[1]**2)
    roots=np.roots([float(v/g[0]) for v in reversed(g)])
    if max(abs(z.imag)/max(abs(z),1e-100) for z in roots)>1e-5:
        f=sp.Poly.from_list(list(g[::-1]),sp.Symbol('x'))
        if sum(k for _,k in f.intervals())<f.degree():return -1
    roots=sorted(abs(i) for i in roots)
    return min((a-b)/(a+b) for a,b in zip(roots[1:],roots))
random.seed(123)
start=time.monotonic();i=0;worst=(1,None)
while i<12000 and time.monotonic()-start<180:
    M=sample(random.randrange(5,13),random.randrange(2,5))
    v=check(M)
    if v<worst[0]:worst=(v,(M,gam(M)[0]))
    if v<0:break
    i+=1
    if i%500==0:
        for fn in (gam,subs):fn.cache_clear()
print(i,worst)
```

