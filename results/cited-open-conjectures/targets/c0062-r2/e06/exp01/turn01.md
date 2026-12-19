```python
from pathlib import Path
import tempfile
work = Path(tempfile.mkdtemp(prefix="macdonald_prefix_", dir="."))
src = r'''
from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import product
from math import prod

@cache
def parts(n, m=None):
    if n == 0:
        return ((),)
    if m is None:
        m = n
    return tuple((i,)+u for i in range(min(n,m),0,-1) for u in parts(n-i,i))

@cache
def dom(x,y):
    if sum(x) != sum(y):
        return False
    return all(sum(x[:r]) >= sum(y[:r]) for r in range(1,len(y)+1))

@cache
def cuts(x,y):
    return tuple(r for r in range(1,len(y)) if sum(x[:r]) == sum(y[:r]))

def split(x,y,r):
    w = x[r-1]
    return (tuple(v-w for v in x[:r] if v>w),
            tuple(v-w for v in y[:r] if v>w), x[r:], y[r:])

@cache
def cells(x):
    return {(i,j):(v-j-1, sum(u>j for u in x[i+1:]))
            for i,v in enumerate(x) for j in range(v)}

@cache
def cfac(x):
    return Counter((a,l+1) for a,l in cells(x).values())

@cache
def strips(x):
    out = {}
    for u in product(*(range((x+(0,))[i+1],v+1) for i,v in enumerate(x))):
        y = tuple(i for i in u if i)
        if y != x:
            out.setdefault(sum(x)-sum(y),[]).append(y)
    return out

@cache
def psifac(x,y):
    # Horizontal-strip branching P_x[X+z]: b_y/b_x on R minus C.
    xc,yc = cells(x),cells(y)
    new = xc.keys()-yc.keys()
    rows,cols = {i for i,j in new},{j for i,j in new}
    f = Counter()
    for i,j in yc:
        if i not in rows or j in cols:
            continue
        for shape,sign in ((yc,1),(xc,-1)):
            a,l = shape[i,j]
            f[a,l+1] += sign
            f[a+1,l] -= sign
    return {p:e for p,e in f.items() if e}

def ev(f,q,t):
    num = den = 1
    for (a,b),e in f.items():
        v = 1-q**a*t**b
        if e>0: num *= v**e
        else: den *= v**(-e)
    return Fraction(num,den)

def comp(x,N,w):
    return tuple(w-v for v in reversed(x+(0,)*(N-len(x))) if v<w)

def class14(x,y):
    if cuts(x,y): return "prefix"
    if len(x)==len(y): return "column"
    N,w = len(y),x[0]
    z = comp(x,N,w)
    if sum(z)<=12: return "old complement"
    if sum(z)==13 and all(cfac(x)[p]>=e for p,e in cfac(z).items()):
        return "size-13 complement, hooks cancel"
    return "direct"

def matrices(N,q,t):
    H,J,A = {():{():1}}, {():{():1}}, {((),()):1}
    @cache
    def weights(x,z):
        f = psifac(x,z)
        g = Counter(f)
        g.update(cfac(x))
        g.subtract(cfac(z))
        return ev(f,0,t), ev({p:e for p,e in g.items() if e},q,t)
    for n in range(1,N+1):
        for x in reversed(parts(n)):
            H[x],J[x]={},{}
            for y in parts(n):
                if not dom(x,y): continue
                a=b=0
                for z in strips(x).get(y[0],()):
                    tail=y[1:]
                    if tail not in H[z]: continue
                    v,w=weights(x,z)
                    a+=v*H[z][tail]
                    b+=w*J[z][tail]
                assert a.denominator==b.denominator==1
                H[x][y],J[x][y]=int(a),int(b)
            rem=J[x].copy()
            for y in parts(n):
                if y not in rem: continue
                v=rem[y]
                for z,h in H[y].items():
                    if z!=y: rem[z]-=v*h
                assert v % ((1-t)**n)==0
                A[x,y]=v//((1-t)**n)
    return A
'''
(work/"prefixcalc.py").write_text(src)
import sys
sys.path.insert(0,str(work))
from prefixcalc import *
A=matrices(14,4,2)
print("workspace",work)
by=Counter()
tests=Counter()
for (x,y),a in A.items():
    n=sum(x)
    for r in cuts(x,y):
        u,v,g,d=split(x,y,r)
        hooks=prod(2**(2*arm+leg+1)-1
                   for (i,j),(arm,leg) in cells(x).items()
                   if i<r and j<x[r-1])
        assert a==A[u,v]*A[g,d]*hooks,(x,y,r)
        tests[n]+=1
    if n==14:
        by[class14(x,y)]+=1
print("exact prefix comparisons by size at (q,t)=(4,2):",sorted(tests.items()))
print("size 14 disjoint counts (prefix first):",dict(by),"dominated",sum(by.values()))
print("nonpositive evaluated dominated entries:",sum(v<=0 for v in A.values()))
```
