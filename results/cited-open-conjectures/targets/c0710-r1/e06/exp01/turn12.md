```python
from collections import Counter, defaultdict
from functools import lru_cache
from fractions import Fraction as F
from itertools import combinations
from math import gcd, isqrt, prod
from sympy import Poly, factorint, primerange, symbols

# The preceding centered sieve did not check sextets at OTHER centers.
# Exhaust that possibility, including every possible position of hit 13.
def ins(B,x):
    while x:
        k=x.bit_length()-1
        if k not in B:
            B[k]=x
            return
        x^=B[k]

@lru_cache(maxsize=200000)
def loc(x,p):
    assert x
    if not p: return int(x<0)
    v=0
    while x%p==0:
        x//=p
        v^=1
    if p==2: return v | ((((x-1)//2)&1)<<1) | ((((x*x-1)//8)&1)<<2)
    return v | (int(pow(x%p,(p-1)//2,p)!=1)<<1)

def hil(a,b,p):
    if not p: return a&b
    u,v=a&1,b&1
    if p==2: return ((a>>1)&(b>>1)&1) ^ (u*(b>>2)) ^ (v*(a>>2))
    return (u*v*((p-1)//2) ^ u*(b>>1) ^ v*(a>>1))&1

@lru_cache(None)
def supp(n): return tuple(map(int,factorint(n)))

@lru_cache(None)
def bound(e):
    dif=[v-u for u,v in combinations(e,2)]
    S=sorted({2}.union(*(supp(d) for d in dif)))
    G,rows=[-1]+S,{}
    for p in [0]+S:
        L=1 if not p else 3 if p==2 else 2
        B={}
        for r in e:
            a=[r-z for z in e]
            a[a.index(0)]=prod(t for t in a if t)
            ins(B,loc(a[0],p) | loc(a[1],p)<<L)
        if p:
            for j in range(-2,20):
                if len(B)==L: break
                den,step=p**max(-j,0),p**max(j,0)
                for r in e:
                    if len(B)==L: break
                    for u in range(1,17 if p==2 else 2*p):
                        if not u%p: continue
                        a=[den*(r-z)+u*step for z in e]
                        if 0 in a: continue
                        b,c,d=(loc(t,p)^loc(den,p) for t in a)
                        if b^c^d: continue
                        ins(B,b | c<<L)
                        if len(B)==L: break
        for w in B.values():
            b,c=w%(1<<L),w>>L
            ins(rows,sum(hil(loc(q,p),t,p)<<(j*len(G)+i)
                         for j,t in enumerate((c,b)) for i,q in enumerate(G)))
    ans=2*len(G)-len(rows)-2
    assert ans>=0
    return ans

def sqrtq(q):
    q=F(q)
    if q<0: return None
    a,b=isqrt(q.numerator),isqrt(q.denominator)
    return F(a,b) if a*a==q.numerator and b*b==q.denominator else None

X=symbols('X')
def roots(poly):
    return {F(int(t.p),int(t.q)) for t in Poly(poly,X,domain='QQ').ground_roots()}

@lru_cache(None)
def torsion_x(e):
    f=lambda x:prod(x-u for u in e)
    d=0
    for p in primerange(3,81):
        if len({u%p for u in e})<3: continue
        sq={y*y%p for y in range(1,p)}
        n=1+sum(1 if not f(x)%p else 2*int(f(x)%p in sq) for x in range(p))
        d=gcd(d,n)
        if d==4: return set(map(F,e))
    a,b,c=-sum(e),sum(u*v for u,v in combinations(e,2)),-prod(e)
    N=X**4-2*b*X**2-8*c*X+b*b-4*a*c
    D=4*(X**3+a*X**2+b*X+c)
    layer=set(map(F,e)) | {x for x in roots(3*X**4+4*a*X**3+6*b*X**2+12*c*X+4*a*c-b*b)
                           if sqrtq(f(x)) is not None}
    allx=set(layer)
    for _ in range(2):
        halves={x for v in layer for x in roots(N-v*D)
                if f(x) and sqrtq(f(x)) is not None}
        layer=halves-allx
        allx|=halves
    return allx

@lru_cache(None)
def excluded(d):
    e=tuple(x*x for x in d)
    if bound(e)==0:
        cand=torsion_x(e)
    else:
        P=prod(e)
        E=tuple(sorted(-P//a for a in e))
        if bound(E): return False
        cand={-P/x for x in torsion_x(E) if x}
    for v in cand:
        z=sqrtq(v)
        if z is None or sqrtq(prod(v-a for a in e)) is None: continue
        for s in (z,-z):
            terms=[s+eps*k for k in d for eps in (-1,1)]
            if 0 not in terms and all(sqrtq(t/terms[0]) is not None for t in terms):
                return False
    return True

def canon(xs,scale=False):
    a=min(xs)
    v=tuple(sorted(i-a for i in xs))
    if scale:
        g=gcd(*v)
        v=tuple(i//g for i in v)
    return min(v,tuple(v[-1]-i for i in reversed(v)))

new={(0,1,6,17,18,27),(0,1,7,14,25,27),
     (0,1,12,16,21,25),(0,2,4,21,25,27)}
forbidden=set(new)
raw={}
for parity in (0,1):
    ds=tuple(range(2-parity,57,2))
    bad=set()
    for d in combinations(ds,3):
        g=gcd(*d)
        if excluded(tuple(v//g for v in d)):
            bad.add(d)
            forbidden.add(canon([s*v for v in d for s in (-1,1)],True))
    raw[parity]=bad
print("distinct certified six-hit obstructions through span 56",len(forbidden),flush=True)

span={4:4,5:7,6:12,7:15,8:22,9:26,10:35,11:40,12:51}
def short_ok(xs):
    if any(xs[j+k-1]-xs[j]<w for k,w in span.items() for j in range(len(xs)-k+1)):
        return False
    m=sum(1<<x for x in xs)
    if any(m & (m>>h) & (m>>(2*h)) & (m>>(3*h)) for h in range(1,xs[-1]//3+1)):
        return False
    return not (m & (m>>2) & (m>>13) & (m>>22) & (m>>33) & (m>>35))

@lru_cache(maxsize=100000)
def shape(s): return canon(s,True)

def obstruction(xs):
    for s in combinations(xs,6):
        k=shape(s)
        if k in forbidden: return s,k
    return None

old13=[(0,2,7,19,21,26,27,28,33,35,47,52,54),
       (0,3,6,15,16,26,28,30,40,41,50,53,56)]
for xs in old13:
    print("centered 13-mask",xs,"off-center exclusion witness",obstruction(xs),flush=True)

bases=[]
extensions=set()
for parity in (0,1):
    ds=tuple(range(2-parity,57,2))
    bad=raw[parity]
    pre=[]
    for D in combinations(ds,6):
        if any(t in bad for t in combinations(D,3)): continue
        xs=tuple(sorted((D[-1]+s*v)//2 for v in D for s in (-1,1)))
        if short_ok(xs): pre.append(xs)
    survivors=[xs for xs in pre if not obstruction(xs)]
    print("parity",parity,"short-admissible 12-hit bases after centered sieve",len(pre),
          "after all-center sieve",len(survivors),"remaining bases",survivors,flush=True)
    bases.extend(survivors)
    for xs in survivors:
        for i in range(xs[-1]-56,57):
            if i in xs: continue
            ys=canon((*xs,i))
            if short_ok(ys) and not obstruction(ys): extensions.add(ys)

print("distinct 13-hit extensions left up to translation/reflection",len(extensions),
      "reflection-symmetric",sum(tuple(v[-1]-i for i in reversed(v))==v for v in extensions))
print("first remaining extensions",sorted(extensions)[:5])

# Select high-coverage targets for a full descent only on remaining masks.
incidence=defaultdict(set)
for xs in extensions:
    for s in combinations(xs,6):
        if s[-1]-s[0]<=28:
            incidence[shape(s)].add(xs)
left=set(extensions)
greedy=[]
while left and incidence:
    I=max(incidence,key=lambda k:(len(incidence[k]&left),-k[-1],tuple(-i for i in k)))
    n=len(incidence[I]&left)
    if not n: break
    greedy.append((I,n,len(incidence[I])))
    left-=incidence.pop(I)
print("greedy targets (I, new masks, masks before greedy selection)",greedy[:35],
      "total target count",len(greedy),"uncovered by any short sextet",len(left))
```
