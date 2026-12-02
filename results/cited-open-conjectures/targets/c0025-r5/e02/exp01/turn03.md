```python
from itertools import permutations, product, combinations
from collections import deque
from pathlib import Path
import numpy as np

# Minimal F4 module in characteristic two: the short-root ideal in the
# Chevalley Lie algebra, with 24 root vectors and two short coroots.
axes = [tuple(2*s if j == i else 0 for j in range(4))
        for s in (1,-1) for i in range(4)]
short = axes + list(product((-1,1), repeat=4))
long = [tuple((a if j == i else b if j == k else 0)
              for j in range(4))
        for i,k in combinations(range(4),2) for a,b in product((-2,2),repeat=2)]
roots = set(short+long)
dot = lambda a,b: sum(i*j for i,j in zip(a,b))
def plus(a,b,t=1):
    return tuple(i+t*j for i,j in zip(a,b))
def pair(a,b):
    return 2*dot(a,b)//dot(b,b)
axis,half = axes[3],(1,-1,-1,-1)
def chevy(r):
    from math import comb
    cols = [1<<i for i in range(26)]
    for j,s in enumerate(short):
        if s == tuple(-v for v in r):
            cols[j] ^= (1<<short.index(r)) | ((pair(half,r)%2)<<24) | ((pair(axis,r)%2)<<25)
        else:
            p = 0
            while plus(s,r,-p-1) in roots:
                p += 1
            k = 1
            while plus(s,r,k) in roots:
                if comb(p+k,k)%2:
                    cols[j] ^= 1<<short.index(plus(s,r,k))
                k += 1
    for j,h in enumerate((axis,half)):
        if pair(r,h)%2:
            cols[24+j] ^= 1<<short.index(r)
    return tuple(cols)
def apply(m,x):
    y = 0
    while x:
        b = x & -x
        y ^= m[b.bit_length()-1]
        x -= b
    return y
def mul(m,n):
    return tuple(apply(m,x) for x in n)
def tab(m):
    t = [0]
    for v in m:
        t += [a^v for a in t]
    return np.array(t,dtype=np.uint32)
def applymany(m,x):
    y = np.zeros_like(x)
    for i in range(0,len(m),8):
        t = tab(m[i:i+8])
        y ^= t[(x>>i) & (len(t)-1)]
    return y
def simul_orbit(gens,start,limit):
    seen = np.zeros(limit,dtype=bool)
    front = np.array([start], dtype=np.uint32)
    seen[front] = True
    while len(front):
        new = np.unique(np.concatenate([applymany(m,front) for m in gens]))
        front = new[~seen[new]]
        seen[front] = True
    return np.flatnonzero(seen).astype(np.uint32)
def signpairs(rr):
    return [s for r in rr for s in (r,tuple(-v for v in r))]
simples = [(0,2,-2,0),(0,0,2,-2),axis,half]
Ggens = [chevy(r) for r in signpairs(simples)]
O = simul_orbit(Ggens,1<<24,1<<26)
assert len(O)==69888
broot = [(2,-2,0,0),*simples[:3]]
Hgens = [chevy(r) for r in signpairs(broot)]
assert all(m[24]==1<<24 for m in Hgens)
# The span of the eight axis root spaces and h_axis, modulo h_axis,
# is the natural Sp8 module. Its form pairs opposite axes.
nat = [tuple(x&255 for x in m[:8]) for m in Hgens]
assert all(x & ~((1<<24)|255) == 0 for m in Hgens for x in m[:8])
def symp(x,y):
    return (((x>>4 | (x&15)<<4)&y).bit_count()&1)
def tv(v):
    return tuple((1<<i) ^ (v if symp(1<<i,v) else 0) for i in range(8))
j = next(i for i,m in enumerate(nat) if m == tv(8))
lift = {8:Hgens[j]}
q = deque([8])
while q:
    v = q.popleft()
    for a,b in zip(nat,Hgens):
        w = apply(a,v)
        if w not in lift:
            lift[w] = mul(b,mul(lift[v],b))
            q.append(w)
assert len(lift)==255
assert all(tuple(x&255 for x in m[:8])==tv(v) for v,m in lift.items())
np.savez_compressed("f4b4_action.npz",omega=O,
                    lift=np.array([(0,)*26]+[lift[v] for v in range(1,256)],dtype=np.uint32),
                    ggens=np.array(Ggens,dtype=np.uint32))
print("Verified root-group orbit, stabilizer order, transvection lifts:",
      len(O),3311126603366400//len(O),len(lift))
print("Orbit fixed counts for the eight B4 simple root elements:",
      [int(np.count_nonzero(applymany(m,O)==O)) for m in Hgens])

# Enumerate GL8 rational canonical forms that admit a nondegenerate
# invariant alternating form. Compute the exact number of such forms
# by subtracting forms with each possible radical (Birkhoff's formula).
from functools import lru_cache
from math import prod
from fractions import Fraction
from sympy import Poly, symbols
from sympy.polys.domains import GF
x = symbols("x")
def irr(d):
    return [p for p in range((1<<d)+1,2<<d,2)
            if Poly(sum(x**i for i in range(d+1) if p>>i&1),x,domain=GF(2)).is_irreducible]
polys = [p for d in range(1,9) for p in irr(d)]
deg = lambda p:p.bit_length()-1
def rec(p):
    return int(format(p,'b')[::-1],2)
def pmul(p,q):
    return (p ^ pmul(p,q-1) if q&1 else pmul(p,q//2)<<1) if q else 0
@lru_cache(None)
def ppow(p,k):
    return pmul(p,ppow(p,k-1)) if k else 1
def cols(t):
    m = []
    for p,ls in t:
        for k in ls:
            a = ppow(p,k)
            n = deg(a)
            i = len(m)
            m += [1<<(i+j+1) for j in range(n-1)]+[(a^(1<<n))<<i]
    return tuple(m)
def altkernel(m):
    n=len(m)
    pairs=list(combinations(range(n),2))
    basis={}
    for i,j in pairs:
        row=0
        for k,(a,b) in enumerate(pairs):
            val=((m[i]>>a & m[j]>>b) ^ (m[i]>>b & m[j]>>a)) & 1
            row |= (val ^ ((i,j)==(a,b))) << k
        while row:
            b=row.bit_length()-1
            if b not in basis:
                basis[b]=row
                break
            row^=basis[b]
    null=[]
    for i in range(len(pairs)):
        if i not in basis:
            v=1<<i
            for b in sorted(basis):
                v |= ((basis[b]&v).bit_count()%2)<<b
            null.append(v)
    return null
@lru_cache(None)
def subparts(ls):
    if not ls:
        return ((),)
    return tuple(sorted({(k,)+t if k else () for k in range(ls[0]+1)
                         for t in subparts(ls[1:]) if not t or t[0]<=k}))
def gaussian(n,k,q):
    return prod(q**(n-i)-1 for i in range(k))//prod(q**(k-i)-1 for i in range(k))
def col(ls,j):
    return sum(k>=j for k in ls)
def quotcount(ls,us,q):
    v=1
    for j in range(1,ls[0]+1):
        a,b,c=col(ls,j),col(us,j),col(us,j+1)
        v *= q**(c*(a-b))*gaussian(a-c,b-c,q)
    return v
@lru_cache(None)
def nd(t):
    n=sum(deg(p)*sum(ls) for p,ls in t)
    if n%2: return 0
    if not t: return 1
    total=1<<len(altkernel(cols(t)))
    for parts in product(*(subparts(ls) for p,ls in t)):
        u=tuple((p,us) for (p,ls),us in zip(t,parts) if us)
        if u!=t:
            total-=nd(u)*prod(quotcount(ls,us,1<<deg(p)) for (p,ls),us in zip(t,parts))
    assert total>=0
    return total
def cgl(t):
    v=Fraction(1)
    for p,ls in t:
        q=1<<deg(p)
        v*=q**sum(col(ls,i)**2 for i in range(1,ls[0]+1))
        for k in set(ls):
            for j in range(1,ls.count(k)+1):
                v*=1-Fraction(1,q**j)
    assert v.denominator==1
    return int(v)
def partitions(n,hi):
    if n==0: yield ()
    for k in range(min(n,hi),0,-1):
        for s in partitions(n-k,k):
            yield (k,)+s
families=[(p,) if p==rec(p) else (p,rec(p)) for p in polys if p<=rec(p)]
def types(n,start=0):
    if n==0: yield ()
    for i in range(start,len(families)):
        fam=families[i]
        w=len(fam)*deg(fam[0])
        for k in range(1,n//w+1):
            for ls in partitions(k,k):
                for rest in types(n-k*w,i+1):
                    yield tuple((p,ls) for p in fam)+rest
data=[(t,cols(t),altkernel(cols(t)),nd(t),cgl(t)) for t in types(8) if nd(t)]
assert sum(Fraction(a,b) for _,_,_,a,b in data)==1
import json
Path("sp8_gl_types.json").write_text(json.dumps(data))
print("Symplectic GL types, sum of their exact masses:",len(data),1)
print("Reusable data:",[(s,Path(s).stat().st_size) for s in ("f4b4_action.npz","sp8_gl_types.json")])
```
