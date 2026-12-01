```python
# Work with isomorphism types of lower intervals, not a listing of all flats.
# This lets integer arithmetic handle even projective geometries with huge q.
import tempfile, pathlib
work = pathlib.Path(tempfile.mkdtemp(prefix="dual_chow_"))
src = r'''
from functools import lru_cache as cache
from collections import Counter
from math import comb, prod
import sympy as sp
from itertools import product
cache=cache(None)
O=('b',0)
def B(r): return ('b',r)
def U(r,n):
    if r==0 or r==n or r==1: return B(r)
    return ('u',r,n)
def PG(r,q): return B(r) if r<=1 or q==1 else ('g',r,q)
def AG(r,q): return B(r) if r<=1 else U(2,q) if r==2 else ('a',r,q)
def K(n): return B(n-1) if n<=2 else ('k',n-1)
def D(r,q): return B(r) if r<=1 else ('h',r,q)
def tr(r,m):
    if r==0: return O
    if r==1: return B(1)
    if r>=m[1]: return m
    if m[0]=='b': return U(r,m[1])
    if m[0]=='u': return U(r,m[2])
    if m[0]=='t': return tr(r,m[2])
    return ('t',r,m)
def DS(*args):
    v=[]; k=0
    for m in args:
        if m[0]=='s': v.extend(m[2])
        elif m!=O: v.append(m)
    k=sum(m[1] for m in v if m[0]=='b')
    v=[m for m in v if m[0]!='b']
    if k: v.append(B(k))
    if not v: return O
    if len(v)==1: return v[0]
    return ('s',sum(m[1] for m in v),tuple(sorted(v)))
@cache
def gb(n,k,q):
    if k<0 or k>n: return 0
    if not k or k==n: return 1
    return gb(n-1,k-1,q)+q**k*gb(n-1,k,q)
@cache
def parts(n,k=1):
    if not n: return ((),)
    return tuple((j,)+s for j in range(k,n+1) for s in parts(n-j,j))
from math import factorial
@cache
def partcount(p):
    return factorial(sum(p))//prod(factorial(i) for i in p)//prod(factorial(v) for v in Counter(p).values())
@cache
def lower(m,j):
    t,r,*p=m
    if j<0 or j>r: return {}
    if j==0: return {O:1}
    if j==r: return {m:1}
    if t in ('b','u'): return {B(j):comb(p[0] if p else r,j)}
    if t=='g': return {PG(j,p[0]):gb(r,j,p[0])}
    if t=='a': return {AG(j,p[0]):p[0]**(r-j)*gb(r-1,j-1,p[0])}
    if t=='t': return lower(p[0],j)
    c=Counter()
    if t=='s':
        a,*rest=p[0]; b=DS(*rest)
        for i in range(max(0,j-b[1]),min(j,a[1])+1):
            for f,h in lower(a,i).items():
                for g,k in lower(b,j-i).items(): c[DS(f,g)]+=h*k
    if t=='k':
        for s in parts(r+1):
            if len(s)==r+1-j:
                c[DS(*(K(i) for i in s))]+=partcount(s)
    if t=='h':
        q,=p
        for z in range(j+1):
            for s in parts(r-z):
                if len(s)==r-j:
                    c[DS(D(z,q),*(K(i) for i in s))]+=comb(r,z)*partcount(s)*q**(j-z)
    return c
@cache
def FH(m):
    r=m[1]
    if not r: return (1,),(1,)
    f=[0]*(r+1); h=[0]*r
    for j in range(r):
        v=[0]*(j+1)
        for u,n in lower(m,j).items():
            for i,a in enumerate(FH(u)[0]): v[i]+=n*a
        sign=(-1)**(r-j+1)
        # F*: [r-j+1]_x; H* = F* + sum (-x)^(r-j) F*_lower.
        for i,a in enumerate(v):
            for k in range(i,i+r-j+1): f[k]+=sign*a
            for k in range(i,i+r-j): h[k]+=sign*a
    return tuple(f),tuple(h)
def gamma(h):
    d=len(h)-1
    assert h==h[::-1]
    g=[]
    for j in range(d//2+1):
        g.append(h[j]-sum(a*comb(d-2*i,j-i) for i,a in enumerate(g)))
    return tuple(g)
X=sp.Symbol("x")
def rr(g):
    g=list(g)
    while g and not g[-1]:g.pop()
    if len(g)<3: return True
    if len(g)==3: return g[1]**2>=4*g[0]*g[2]
    p=sp.Poly.from_list(g[::-1],X,domain=sp.ZZ)
    return all(t.count_roots(-sp.oo,0)==t.degree() for t,m in p.sqf_list()[1])
'''
(work/'engine.py').write_text(src)
exec(src)
for m in [U(3,4),B(5),PG(6,5),AG(6,5),K(7),D(6,10),tr(6,DS(PG(4,17),K(5)))]:
    f,h=FH(m); g=gamma(h)
    print(str(m),h if m[1]<5 else g,rr(g))
print("scratch:",work)
```

