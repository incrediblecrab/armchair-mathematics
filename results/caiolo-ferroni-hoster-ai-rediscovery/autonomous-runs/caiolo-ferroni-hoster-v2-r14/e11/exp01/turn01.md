```python
from pathlib import Path
src = r'''
from functools import cache
from itertools import combinations
from math import comb, factorial, frexp, ldexp, sqrt
from fractions import Fraction
import numpy as np

NMAX = 72
BITS = factorial(NMAX).bit_length() + 2*NMAX + 6
BASE = 1 << BITS
MASK = BASE-1

def unpack(v, k):
    out = []
    for _ in range(k):
        a = v & MASK
        if a >= BASE//2: a -= BASE
        out.append(a)
        v = (v-a) >> BITS
    assert v == 0
    return out

def pack(v):
    a = 0
    for b in reversed(v): a = (a << BITS) + b
    return a

@cache
def choose(n):
    return tuple(comb(n,k) for k in range(n))

def rank(a,b,c):
    return min(a+b+c, 2+b+c, 3+c, 4)

@cache
def table(a,b,c):
    # The coordinates are L, P\L, E\P in a nested rank-4 model.
    # Return signed H and its binomial transforms over the first 1 and 2 axes.
    r = rank(a,b,c)
    q = a+b+c-r
    i0 = sum(v*table(i,b,c)[0] for i,v in enumerate(choose(a)))
    j0 = sum(v*table(a,j,c)[1] for j,v in enumerate(choose(b)))
    h = 0
    if q and (not a or rank(a-1,b,c)==r) and (not b or rank(a,b-1,c)==r) and (not c or rank(a,b,c-1)==r):
        k0 = sum(v*table(a,b,k)[2] for k,v in enumerate(choose(c)))
        # S sums signed H over proper NONEMPTY cyclic subsets.
        # (x-1)(-1)^q H = 1-x^q + S(x)-x^q S(1/x), by Props. 4.6-4.7.
        s = unpack(i0+j0+k0,q+1)
        hcoef = []
        u = -1
        for j in range(q):
            u += s[q-j]-s[j]
            hcoef.append(u)
        assert hcoef == hcoef[::-1] and (-1)**q*hcoef[0]>0
        h = pack(hcoef)
    return h, h+i0, h+i0+j0

@cache
def model(n,l=0,p=0):
    assert n<=NMAX and (p==0 or l<=p)
    a,b,c = (l,p-l,n-p) if p else (l,0,n-l)
    q = n-4
    assert rank(a,b,c)==4
    h = unpack((-1)**q*table(a,b,c)[0],q)
    assert h[0]>0
    L = q-1
    g = []
    for j in range(L//2+1):
        g.append(h[j]-sum(v*comb(L-2*i,j-i) for i,v in enumerate(g)))
    assert all(v>0 for v in g)
    return tuple(g)

def add(*gs): return tuple(map(sum,zip(*gs)))
def mul(v,g): return tuple(v*t for t in g)
def sub(f,g): return add(f,mul(-1,g))

@cache
def empty(s):
    n=sum(s)
    u=model(n)
    return add(u,*(sub(model(n,l),u) for l in s))

@cache
def delta(n,legs):
    p=sum(legs)
    u=model(n)
    dp=sub(model(n,0,p),u)
    return add(dp,*(sub(sub(model(n,l,p),model(n,l)),dp) for l in legs))

def gamma(s,blocks):
    return add(empty(tuple(sorted(s))),*(delta(sum(s),tuple(sorted(s[i] for i in B))) for B in blocks))

def ev(g,t):
    if t is None: return (-1)**(len(g)-1)*g[-1]
    a,b=t.as_integer_ratio()
    u=g[-1]; v=1
    for w in g[-2::-1]:
        v*=b
        u=w*v-a*u
    return u

@cache
def separators(n):
    g=model(n)
    roots=np.roots(np.array(g[::-1],dtype=float))
    assert all(abs(v.imag)<1e-10*abs(v.real) and v.real<0 for v in roots)
    roots=sorted(-float(v.real) for v in roots)
    ts=[Fraction(0)]
    for a,b in zip(roots,roots[1:]):
        m,e=frexp(sqrt(a*b))
        ts.append(Fraction(ldexp(round(m*32),e-5)))
    ts.append(None)
    assert all((-1)**j*ev(g,t)>0 for j,t in enumerate(ts))
    return tuple(ts)
'''
path=Path("legpack73_research.py")
if path.exists():
    assert path.read_text()==src
else:
    with path.open("x") as f: f.write(src)
from legpack73_research import *
s=(3,3,4,5)
g=gamma(s,[(0,1),(0,3),(1,2),(2,3)])
assert g==(726,1054688,55563078,444454155,640652739,86229531),g
print("known direct inversion matched:",g)
fano=[B for B in combinations(range(7),3) if (B[0]+1)^(B[1]+1)^(B[2]+1)==0]
ag=[tuple(3*x+(m*x+b)%3 for x in range(3)) for m in range(3) for b in range(3)]
ag.extend(tuple(3*x+y for y in range(3)) for x in range(3))
for name,k,blocks in [('Fano',7,fano),('AG(2,3)',9,ag)]:
    assert len({pair for B in blocks for pair in combinations(sorted(B),2)})==comb(k,2)
    failures=[]; totals=0; polys=set()
    for lo,hi in [(3,4),(3,6),(4,6)]:
        for mask in range(1<<k):
            s=tuple(hi if mask>>i&1 else lo for i in range(k))
            g=gamma(s,blocks)
            key=sum(s),g
            if key in polys: continue
            polys.add(key)
            for j,t in enumerate(separators(sum(s))):
                totals+=1
                if (-1)**j*ev(g,t)<=0:
                    failures.append((s,j,str(t)))
    print(name,"distinct (n,Gamma)",len(polys),"exact signs",totals,"failed",len(failures),failures[:3])
    print("all sizes 3:",gamma((3,)*k,blocks))
print("nested model cache:",model.cache_info(),table.cache_info())
```
