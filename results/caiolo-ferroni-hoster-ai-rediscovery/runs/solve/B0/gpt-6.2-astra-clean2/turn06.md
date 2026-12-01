```python
from functools import lru_cache as C
from math import comb
from collections import Counter
import numpy as np, sympy as sp, random,time
def G(r,q=1):return ('g',r,q if r>=2 else 1)
def T(m,r):
    if r==m[1]:return m
    if r<2:return G(r)
    return ('t',r,m[2] if m[0]=='t' else m)
def P(*ms):
    ms=[s for m in ms for s in (m[2] if m[0]=='p' else [m]) if s[1]]
    b=sum(s[1] for s in ms if s[0]=='g' and s[2]==1)
    ms=[s for s in ms if s[0]!='g' or s[2]!=1]
    if b:ms.append(G(b))
    if not ms:return G(0)
    if len(ms)==1:return ms[0]
    return ('p',sum(s[1] for s in ms),tuple(sorted(ms)))
def L(m,k,q,b):
    if not k:return m
    if b and m[0]=='g' and (m[1]<2 or m[2]==q):return G(k+m[1],q)
    return ('l',k+m[1],(m,k,q,b))
@C(None)
def qb(n,k,q):
    if k==0 or k==n:return 1
    return qb(n-1,k-1,q)+q**k*qb(n-1,k,q)
@C(None)
def subs(M):
    t,r,o=M
    if t=='g':return {G(k,o):qb(r,k,o) for k in range(r+1)}
    if t=='t':return {M:1,**{m:c for m,c in subs(o).items() if m[1]<r}}
    out=Counter()
    if t=='p':
        for a,u in subs(o[0]).items():
            for b,v in subs(P(*o[1:])).items():out[P(a,b)]+=u*v
    elif t=='l':
        m,k,q,b=o
        for a,u in subs(m).items():
            for j in range(k+1):
                if a[1] or b or j==0:
                    out[L(a,j,q,b) if a[1] else G(j,q)]+=u*qb(k,j,q)*q**((k-j)*a[1])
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
def sample(r,h,q):
    if r<=1:return G(r)
    k=random.choices('glpt',weights=([2,4,3,2] if h else [4,2,0,0]))[0]
    if k=='g':return G(r,random.choice([1,2,q]))
    if k=='t':return T(sample(r+random.randint(1,3),h-1,q),r)
    a=random.randint(1,r-1)
    if k=='l':
        return L(sample(a,h-1,q) if h else G(a),r-a,random.choice([q,q,2,4]),random.randrange(2))
    return P(sample(a,h-1,q),sample(r-a,h-1,q))
def check(M):
    g=gam(M)[0]
    if len(g)==3:return float((g[1]**2-4*g[0]*g[2])/g[1]**2)
    roots=np.roots([float(v/g[0]) for v in reversed(g)])
    if max(abs(z.imag)/max(abs(z),1e-100) for z in roots)>1e-5:
        f=sp.Poly.from_list(list(g[::-1]),sp.Symbol('x'))
        if sum(k for _,k in f.intervals())<f.degree():return -1
    roots=sorted(abs(i) for i in roots)
    return min((a-b)/(a+b) for a,b in zip(roots[1:],roots))
random.seed(43)
start=time.monotonic();i=0;worst=(1,None)
while i<40000 and time.monotonic()-start<210:
    q=random.choice([4,64,256,2**16])
    M=sample(random.randrange(5,12),random.randrange(1,6),q)
    v=check(M)
    if v<worst[0]:worst=(v,(M,gam(M)[0]))
    if v<0:break
    i+=1
    if i%500==0:
        for fn in (gam,subs):fn.cache_clear()
print(i,worst)
```
