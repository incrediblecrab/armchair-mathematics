```python
from math import comb,prod,factorial
from functools import lru_cache as memo
from itertools import product
from collections import Counter
import numpy as np
from random import Random
rng=Random(620)
@memo(None)
def Q(n,k,q):
    return 1 if k==0 or k==n else Q(n-1,k-1,q)+q**k*Q(n-1,k,q)
def B(r):return ('B',r)
def U(r,n):return B(r) if n==r or r<=1 else ('U',r,n)
def P(r,q):return B(r) if r<=1 else ('P',r,q)
def L(r):return B(r) if r<=1 else ('L',r)
def D(r,m):return B(r) if r<=1 else ('D',r,m)
def X(*args):
    v=[];b=0
    for a in args:
        for t in (a[2] if a[0]=='X' else (a,)):
            if t[0]=='B':b+=t[1]
            else:v.append(t)
    if b:v.append(B(b))
    return ('X',sum(s[1] for s in v),tuple(sorted(v))) if len(v)>1 else v[0] if v else B(0)
def J(*args):
    v=tuple(sorted(t for t in args if t[1]>1))
    return ('J',1+sum(s[1]-1 for s in v),v) if len(v)>1 else v[0] if v else B(1)
def C(u,t,q):
    if not u:return t
    if t[1]<=1:return P(u+t[1],q)
    return ('C',u+t[1],u,t,q)
@memo(None)
def partitions(n,lo=1):
    return ((),) if not n else tuple((j,)+p for j in range(lo,n+1) for p in partitions(n-j,j))
def npart(n,p):return factorial(n)//prod(factorial(i) for i in p)//prod(factorial(v) for v in Counter(p).values())
def points(t):return t[2] if t[0]=='U' else Q(t[1],1,t[2]) if t[0]=='P' else t[1]
@memo(None)
def lower(t):
    k,r,*a=t
    if k=='B':return {B(i):comb(r,i) for i in range(r+1)}
    if k=='P':return {P(i,a[0]):Q(r,i,a[0]) for i in range(r+1)}
    if k=='U':return {**{B(i):comb(a[0],i) for i in range(r)},t:1}
    c=Counter()
    if k=='X':
        for row in product(*(lower(s).items() for s in a[0])):
            c[X(*(y[0] for y in row))]+=prod(y[1] for y in row)
    if k=='J':
        for join in (True,False):
            rows=[]
            for s in a[0]:
                ss=[]
                for v,m in lower(s).items():
                    through=m*points(v)//points(s)
                    ways=through if join else m-through
                    if ways:ss.append((v,ways))
                rows.append(ss)
            for row in product(*rows):
                c[(J if join else X)(*(y[0] for y in row))]+=prod(y[1] for y in row)
    if k=='C':
        u,h,q=a
        for j in range(u+1):
            for v,m in lower(h).items():
                c[C(j,v,q)]+=Q(u,j,q)*q**((u-j)*v[1])*m
    if k=='L':
        for p in partitions(r+1):c[X(*(L(j-1) for j in p))]+=npart(r+1,p)
    if k=='D':
        m=a[0]
        for z in range(r+1):
            for p in partitions(r-z):
                c[X(D(z,m),*(L(j-1) for j in p))]+=comb(r,z)*npart(r-z,p)*m**(r-z-len(p))
    assert c[t]==1,(t,c)
    return dict(c)
@memo(None)
def ker(k):
    return tuple((-1)**(k+j+1)*comb(k-j,j) for j in range(k//2+1))
def calc(level,d,aug):
    a=[0]*((d+aug-1)//2+1)
    for s,b in enumerate(level[:d]):
        for i,v in enumerate(b):
            for j,h in enumerate(ker(d-s+aug-1)):a[i+j]+=h*v*(1 if aug else -1)
    return tuple(a)
@memo(None)
def fg(t):return calc(lev(t),t[1],1) if t[1] else (1,)
@memo(None)
def lev(t):
    a=[[0]*(j//2+1) for j in range(t[1])]
    for v,m in lower(t).items():
        if v==t:continue
        row=a[v[1]]
        for k,b in enumerate(fg(v)):row[k]+=m*b
    return a
near=(1e100,None);tested=0;bad=None
def visit(t):
    global near,tested,bad
    for d in range(5,t[1]+1):
        g=calc(lev(t),d,0);tested+=1
        if len(g)==3 and g[0]*g[2]:
            ratio=g[1]**2/(4*g[0]*g[2])
            if ratio<near[0]:near=(ratio,(t,d,g))
        roots=np.roots([float(v/max(g)) for v in g[::-1]])
        if max(abs(z.imag)/(1e-100+abs(z)) for z in roots)>1e-6:
            import sympy as sp
            x=sp.Symbol('x');p=sp.Poly.from_list(g[::-1],x)
            if sum(k for _,k in p.intervals())<p.degree():bad=(t,d,g);return
for r in range(5,13):
    for m in [1,2,5,1000,10**8]:visit(D(r,m))
for _ in range(420):
    pieces=[]
    for j in range(rng.choice([2,2,3])):
        r=rng.randint(2,5)
        pieces.append(rng.choice([U(r,rng.randrange(r,r+150)),P(r,rng.choice([2,3,7,101,10009])),B(r)]))
    visit(J(*pieces))
    if bad:break
for _ in range(250):
    q=rng.choice([2,3,11,101]);u=rng.randint(1,4)
    t=X(*(rng.choice([P(rng.randint(2,4),q),B(rng.randint(2,4)),U(2,rng.randint(3,q+1))]) for j in range(2)))
    visit(C(u,t,q))
    if bad:break
print("Truncated Dowling geometries, parallel connections and projective cones:",tested,"bad:",bad,"closest quadratic:",near)
```
