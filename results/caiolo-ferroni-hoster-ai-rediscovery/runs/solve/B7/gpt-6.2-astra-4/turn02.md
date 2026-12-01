```python
import tempfile, pathlib
work = pathlib.Path(tempfile.mkdtemp(prefix="cfh-search-"))
(work/"mat.py").write_text(r'''
from functools import lru_cache as cache0
from math import comb, factorial
from itertools import product
from collections import Counter
import sympy as sp
cache=cache0(None)
def P(d,q): return ('P',d,q) if d>1 else B(d)
def A(d,q): return ('A',d,q) if d>1 else B(d)
def B(d): return ('B',d)
def U(d,n):
    if d==n or d<=1:return B(d)
    return ('U',d,n)
def prod(*args):
    a=[]; b=0
    for z in args:
        for t in (z[2] if z[0]=='X' else [z]):
            if t[0]=='B': b+=t[1]
            else:a.append(t)
    if b:a.append(B(b))
    if not a:return B(0)
    if len(a)==1:return a[0]
    return ('X',sum(t[1] for t in a),tuple(sorted(a)))
def trunc(z,d):
    if d==z[1]:return z
    if d<=1:return B(d)
    if z[0]=='B':return U(d,z[1])
    if z[0]=='U':return U(d,z[2])
    if z[0]=='T':return trunc(z[2],d)
    return ('T',d,z)
@cache
def qb(d,j,q):
    if j<0 or j>d:return 0
    if not j or j==d:return 1
    return qb(d-1,j-1,q)+q**j*qb(d-1,j,q)
@cache
def cuts(z):
    # All flats as (lower interval, upper interval, multiplicity).
    op,d=z[:2]
    if op=='B':return tuple((B(i),B(d-i),comb(d,i)) for i in range(d+1))
    if op=='P':
        q=z[2];return tuple((P(i,q),P(d-i,q),qb(d,i,q)) for i in range(d+1))
    if op=='A':
        q=z[2];return ((B(0),z,1),)+tuple((A(i,q),P(d-i,q),q**(d-i)*qb(d-1,i-1,q)) for i in range(1,d+1))
    if op=='U':
        n=z[2];return tuple((B(i),U(d-i,n-i),comb(n,i)) for i in range(d))+((z,B(0),1),)
    if op=='T':return tuple((a,trunc(b,d-a[1]),m) for a,b,m in cuts(z[2]) if a[1]<d)+((z,B(0),1),)
    if op=='X':
        c={(B(0),B(0)):1}
        for t in z[2]:
            e=Counter()
            for a,b,m in cuts(t):
                for (u,v),k in c.items():e[prod(a,u),prod(b,v)]+=m*k
            c=e
        return tuple((a,b,m) for (a,b),m in c.items())
    raise ValueError(z)
@cache
def mob(z):
    op,d=z[:2]
    if op=='B':return 1
    if op=='P':return z[2]**comb(d,2)
    if op=='U':return comb(z[2]-1,d-1)
    if op=='X':
        from math import prod as mp
        return mp(mob(t) for t in z[2])
    return sum((-1)**(d-a[1]-1)*m*mob(a) for a,b,m in cuts(z) if a[1]<d)
@cache
def H(z):
    d=z[1];p=[mob(z)]+[0]*max(d-1,0)
    for a,b,m in cuts(z):
        k=d-a[1]
        if k<2:continue
        w=m*mob(b)
        for j,c in enumerate(H(a)):
            for i in range(1,k):p[i+j]+=w*c
    assert p==p[::-1]
    return tuple(p)
def gamma(p):
    d=len(p)-1;g=[]
    for j in range(d//2+1):
        g.append(p[j]-sum(c*comb(d-2*i,j-i) for i,c in enumerate(g)))
    return tuple(g)
def cert(g):
    g=list(g)
    while g and not g[-1]:g.pop()
    if len(g)<3:return True
    if len(g)==3:return g[1]**2>=4*g[0]*g[2]
    if len(g)==4:
        d,c,b,a=g
        return b*b*c*c-4*a*c**3-4*b**3*d-27*a*a*d*d+18*a*b*c*d>=0
    p=sp.Poly.from_list(g[::-1],sp.Symbol('t'));return all(f.count_roots(-sp.oo,0)==f.degree() for f,k in p.sqf_list()[1])
''')
import sys;sys.path.insert(0,str(work))
from mat import *
print(work)
for z in [U(3,4),P(6,100),trunc(prod(P(4,4),U(4,20)),6)]:
    p=H(z);print(z,p,gamma(p),cert(gamma(p)))
```
