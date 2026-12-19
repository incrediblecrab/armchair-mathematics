```python
from pathlib import Path
import tempfile, os
work = Path(tempfile.mkdtemp(prefix="mixed4_", dir=".")).resolve()
print("work:", work, flush=True)
print("GMP headers:", any(Path("/usr/include").glob("**/gmp.h")), "gmpxx:", Path("/usr/include/gmpxx.h").exists())

(work/"plan.py").write_text(r'''
from functools import cache
from itertools import product
from collections import Counter, defaultdict
from math import prod
from sympy import cyclotomic_poly, Poly, symbols

@cache
def cols(n,w,cap=40):
    if not w: return ((),) if not n else ()
    return tuple((v,)+z for v in range(min(n,cap),-1,-1) for z in cols(n-v,w-1,v))
def above(b,a):
    return b[0]>=a[0] and b[0]+b[1]>=a[0]+a[1] and b[3]<=a[3]
@cache
def rows(a):
    return tuple(sum(h>i for h in a) for i in range(a[0]))
@cache
def out(a):
    j=max(i for i,v in enumerate(a) if v)
    r=a[j]; x=a[:j]+(0,)*(4-j)
    ys=[]
    for ds in product(*(range(v-u+1) for v,u in zip(x,x[1:]))):
        d=r-sum(ds)
        if d>=0:
            y=tuple(v+h for v,h in zip(x,(d,)+ds))
            if y!=a: ys.append(y)
    return x,r,tuple(ys)
@cache
def down(b,r):
    m=tuple(v-u for v,u in zip(b,b[1:]+(0,)))
    ans=[]
    for tail in product(*(range(min(h,r)+1) for h in m[1:])):
        d=r-sum(tail)
        if 0<=d<=m[0]:
            ans.append(tuple(v-h for v,h in zip(b,(d,)+tail)))
    return tuple(ans)
def grid(n):
    A=cols(n,4)
    S=[a for a in A if a[0]>a[1]>a[2]>a[3]>0]
    T=[b for b in A if b[3]==0 and b[2]>=2 and b[1]-b[2]>=2 and b[0]-b[1]>=6]
    return [(a,b) for a in S for b in T if above(b,a)]
def plan(pairs):
    todo=list(pairs); needed=defaultdict(set); ne=nh=0
    while todo:
        a,b=todo.pop()
        if b in needed[a]: continue
        needed[a].add(b)
        if a==b: continue
        x,r,ys=out(a)
        for y in ys:
            if above(b,y): todo.append((y,b)); ne+=1
        for z in down(b,r):
            if above(z,x): todo.append((x,z)); nh+=1
    return needed,ne,nh

# Index j denotes the cyclotomic Phi_j. All exponents below are signed.
def cy(raw):
    c=Counter()
    for m,e in raw.items():
        assert m>0
        if e:
            for j in range(2,m+1):
                if m%j==0: c[j]+=e
    return Counter({j:v for j,v in c.items() if v})
@cache
def hook(a,k):
    return cy(Counter(k*(s-1-j)+a[j]-i for i,s in enumerate(rows(a)) for j in range(s)))
@cache
def psi(x,y,k):
    raw=Counter(); xr=rows(x); yr=rows(y)
    for i,s in enumerate(xr):
        if yr[i]!=s: continue
        for j in range(s):
            if x[j]==y[j]: continue
            arm=s-1-j; ly=y[j]-1-i; lx=x[j]-1-i
            raw[k*arm+ly+1]+=1; raw[k*(arm+1)+lx]+=1
            raw[k*(arm+1)+ly]-=1; raw[k*arm+lx+1]-=1
    return cy(raw)
def ratio(h,g,p=None):
    v=h.copy(); v.subtract(g)
    if p: v.update(p)
    return v
@cache
def weights(a,k):
    x,r,ys=out(a); h=hook(a,k)
    rr=[ratio(h,hook(x,k))]+[ratio(h,hook(y,k),psi(x,y,k)) for y in ys]
    den=Counter()
    for v in rr: den |= -v
    return den, tuple(v+den for v in rr)
@cache
def gauss(n,r):
    return Counter({j:1 for j in range(2,n+1) if n//j-r//j-(n-r)//j})
@cache
def hl(b,z):
    c=Counter()
    for h,h1,g in zip(b,b[1:]+(0,),z): c.update(gauss(h-h1,h-g))
    return c
@cache
def phi(j):
    u=symbols('u')
    return tuple(map(int,Poly(cyclotomic_poly(j,u),u).all_coeffs()[::-1]))
def norm(c):
    return prod(sum(map(abs,phi(j)))**e for j,e in c.items() if e)
def degree(c):
    return sum((len(phi(j))-1)*e for j,e in c.items())
def D(a,b,k):
    return k*sum(i*v for i,v in enumerate(a))+sum(v*(v-1)//2 for v in b)
''')
import sys, time
sys.path.insert(0,str(work))
from plan import *
for n in (32,36):
    pairs=grid(n); needed,ne,nh=plan(pairs)
    print("n, requested, dependency pairs, Mac terms, HL terms:", n,len(pairs),sum(map(len,needed.values())),ne,nh,flush=True)
    for k in (2,3):
        md=mb=0
        for a,bs in needed.items():
            if len(bs)==1 and a in bs: continue
            den,ws=weights(a,k)
            for w in (den,)+ws:
                md=max(md,degree(w)); mb=max(mb,norm(w).bit_length())
        print("k, max cleared weight degree / l1 bound bits:",k,md,mb, flush=True)
```
