```python
from pathlib import Path
from tempfile import mkdtemp
from importlib.util import find_spec
from ctypes.util import find_library
from shutil import which
import sys, time

work = Path(mkdtemp(prefix="macdonald_4x5_"))
print("Work directory:", work, flush=True)
print("Arithmetic:", {m: bool(find_spec(m)) for m in ("flint", "gmpy2", "numpy")},
      {m: find_library(m) for m in ("flint", "gmp", "gmpxx")},
      "C++:", which("c++"), flush=True)

core = r'''
from functools import cache
from fractions import Fraction
from itertools import product, accumulate
from math import prod
from collections import Counter

@cache
def parts(n, r, cap):
    if n == 0:
        return ((),)
    if r == 0 or r*cap < n:
        return ()
    return tuple((i,)+p for i in range((n+r-1)//r, min(n,cap)+1)
                 for p in parts(n-i,r-1,i))

@cache
def pref(a):
    return tuple(accumulate(a))

def dom(a,b):
    if sum(a)!=sum(b) or len(a)>len(b):
        return False
    return all(x>=y for x,y in zip(pref(a),pref(b)))

@cache
def cols(a):
    return tuple(sum(i>=j for i in a) for j in range(1,max(a,default=0)+1))

@cache
def down(a,s,r):
    ranges=[range(max(lo,hi-s),hi+1) for hi,lo in zip(a,a[1:]+(0,))]
    return tuple(tuple(i for i in b if i) for b in product(*ranges)
                 if sum(b)==sum(a)-s and sum(i>0 for i in b)<=r)

@cache
def up(b,s):
    # All outer shapes interlacing b, with s additional boxes.
    tails=[range(min(s,hi-lo)+1) for hi,lo in zip(b,b[1:]+(0,))]
    out=[]
    for ds in product(*tails):
        first=s-sum(ds)
        if first>=0:
            z=tuple(x+y for x,y in zip(b+(0,), (first,)+ds))
            out.append(tuple(x for x in z if x))
    return tuple(out)

@cache
def hl_exp(a,b):
    mb,ma=Counter(b),Counter(a)
    return tuple(v for j,v in mb.items() if v>ma[j])

@cache
def psi_exp(a,b,k):
    # Horizontal P-branching: product of b_b(cell)/b_a(cell)
    # over changed rows minus changed columns, in factors (1-t^e).
    ca,cb=cols(a),cols(b)
    ex=Counter()
    for i,bi in enumerate(b):
        if a[i]==bi:
            continue
        for j in range(bi):
            if ca[j]!=cb[j]:
                continue
            l=cb[j]-i-1
            x,y=bi-j-1,a[i]-j-1
            ex[k*x+l+1]+=1
            ex[k*(y+1)+l]+=1
            ex[k*(x+1)+l]-=1
            ex[k*y+l+1]-=1
    return tuple(sorted((e,c) for e,c in ex.items() if c))

@cache
def hook_exp(a,k):
    ca=cols(a)
    return tuple(k*(ai-j-1)+ca[j]-i for i,ai in enumerate(a) for j in range(ai))

@cache
def rat(ex,t):
    return Fraction(prod((1-t**e)**c for e,c in ex if c>0),
                    prod((1-t**e)**(-c) for e,c in ex if c<0))

def horizontal_at(k,t):
    @cache
    def U(a,m):
        if not dom(a,m):
            return 0
        if a==m:
            return 1
        b,s=m[:-1],m[-1]
        z=sum(rat(psi_exp(a,p,k),t)*U(p,b)
              for p in down(a,s,len(b)) if dom(p,b))
        return z-sum(prod(1-t**e for e in hl_exp(v,b))*U(a,v)
                     for v in up(b,s) if v!=m and dom(a,v))
    return U

def vertical_at(nmax,k,t,r=5):
    # Independent vertical Pieri rule, in r variables. No horizontal weights used.
    q=t**k
    @cache
    def cell(a,i,j,q):
        arm=a[i]-j-1
        leg=cols(a)[j]-i-1
        return Fraction(1-q**arm*t**(leg+1),1-q**(arm+1)*t**leg)
    @cache
    def vup(b,rise):
        z=b+(0,)*(r-len(b))
        from itertools import combinations
        out=[]
        for I in combinations(range(r),rise):
            a=tuple(z[i]+(i in I) for i in range(r))
            if all(x>=y for x,y in zip(a,a[1:])):
                out.append(tuple(x for x in a if x))
        return out
    @cache
    def vert(a,b,q):
        ca,cb=cols(a),cols(b)
        return prod(cell(a,i,j,q)/cell(b,i,j,q)
                    for i,bi in enumerate(b) if a[i]==bi
                    for j in range(bi) if ca[j]!=cb[j])
    U={():{():1}}
    for n in range(1,nmax+1):
        for a in parts(n,r,n):  # lexicographically increasing
            h=len(a)
            b=tuple(i-1 for i in a if i>1)
            row=Counter()
            for u,c in U[b].items():
                for v in vup(u,h):
                    row[v]+=c*vert(v,u,0)
            assert vert(a,b,q)==1
            for v in vup(b,h):
                if v!=a:
                    c=vert(v,b,q)
                    for m,y in U[v].items():
                        row[m]-=c*y
            U[a]={m:y for m,y in row.items() if y}
    return U
'''
(work/"core.py").write_text(core)
sys.path.insert(0,str(work))
from core import *

for n in (16,24,27):
    A=[a for a in parts(n,4,n) if len(a)==4]
    B=[m for m in parts(n,5,n) if len(m)==5]
    print("Grid:",n,"sources",len(A),"targets",len(B),
          "dominated pairs",sum(dom(a,m) for a in A for m in B),flush=True)

start=time.monotonic()
U=horizontal_at(3,2)
V=vertical_at(16,3,2)
cnt=0
for a in parts(16,4,16):
    if len(a)!=4:
        continue
    H=prod(2**e-1 for e in hook_exp(a,3))
    for m in parts(16,5,16):
        if len(m)==5 and dom(a,m):
            x,y=H*U(a,m),H*V[a].get(m,0)
            assert x==y and Fraction(x).denominator==1,(a,m,x,y)
            cnt+=1
print("Size-16 k=3: independent exact Pieri matches at t=2:",cnt,
      "elapsed seconds",round(time.monotonic()-start,2),flush=True)
```
