```python
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations
from math import gcd, prod
from fractions import Fraction as F
from base64 import b85encode
from struct import pack
from zlib import compress
from sympy import factorint, primerange

# How far do the same genus-two certificates go with FIVE equal-sum
# pairs? Ten hits alone need not win. Do not discard any base on the
# strength of a rank bound or a prospective Chabauty prime alone.
def shape(s):
    v=tuple(i-s[0] for i in s)
    g=gcd(*v)
    v=tuple(i//g for i in v)
    return min(v,tuple(v[-1]-i for i in reversed(v)))

known_nonsym={
 (0,1,6,17,18,27),(0,1,7,14,25,27),(0,1,12,16,21,25),(0,2,4,21,25,27),
 (0,2,9,11,42,44),(0,5,22,23,45,50),(0,3,6,25,30,52),(0,3,8,13,15,25),
 (0,3,12,19,36,40),(0,1,3,7,14,17),(0,2,3,9,14,20),(0,2,8,11,18,23),
 (0,2,3,10,13,23),(0,1,5,12,19,24),(0,1,14,20,23,27),(0,3,10,18,21,28)}
def ins(B,z):
    while z:
        j=z.bit_length()-1
        if j not in B:
            B[j]=z
            return
        z^=B[j]

@lru_cache(maxsize=180000)
def loc(v,p):
    assert v
    if not p: return int(v<0)
    z=0
    while v%p==0:
        v//=p
        z^=1
    if p==2: return z|((((v-1)//2)&1)<<1)|((((v*v-1)//8)&1)<<2)
    return z|(int(pow(v%p,(p-1)//2,p)!=1)<<1)
def hil(a,b,p):
    if not p: return a&b
    u,v=a&1,b&1
    if p==2: return ((a>>1)&(b>>1)&1)^(u*(b>>2))^(v*(a>>2))
    return (u*v*((p-1)//2)^u*(b>>1)^v*(a>>1))&1

@lru_cache(None)
def supp(n): return tuple(map(int,factorint(n)))

@lru_cache(None)
def bound(e):
    dif=[v-u for u,v in combinations(e,2)]
    S=sorted({2}.union(*(supp(d) for d in dif)))
    G,rows=[-1]+S,{}
    n=len(e)-1
    for p in [0]+S:
        L=1 if not p else 3 if p==2 else 2
        goal=n*L//2
        B={}
        def take(b):
            f=0
            for t in b: f^=t
            assert not f
            ins(B,sum(t<<(j*L) for j,t in enumerate(b[:-1])))
        for r in e:
            a=[r-z for z in e]
            a[a.index(0)]=prod(t for t in a if t)
            take(tuple(loc(t,p) for t in a))
        if p and len(B)<goal:
            if n==2: levels=range(-2,20)
            else:
                levels=set(range(-3,4))
                for d in dif:
                    k=0
                    while d%p==0:
                        d//=p
                        k+=1
                    levels.update(range(max(0,k-2),k+5))
                levels=sorted(levels)
            for k in levels:
                if len(B)==goal: break
                den,step=p**max(-k,0),p**max(k,0)
                c=loc(den,p)
                for r in e:
                    if len(B)==goal: break
                    for u in range(1,17 if p==2 else 2*p):
                        if not u%p: continue
                        a=[den*(r-z)+step*u for z in e]
                        if 0 in a: continue
                        b=[loc(t,p)^c for t in a]
                        f=0
                        for t in b: f^=t
                        if not f: take(b)
                        if len(B)==goal: break
        assert len(B)<=goal
        table=[sum(hil(loc(g,p),s,p)<<i for i,g in enumerate(G)) for s in range(1<<L)]
        for w in B.values():
            b=[(w>>(j*L))%2**L for j in range(n)]
            f=0
            for t in b: f^=t
            ins(rows,sum(table[t^f]<<(j*len(G)) for j,t in enumerate(b)))
    ans=n*len(G)-len(rows)-n
    assert ans>=0
    return ans

@lru_cache(None)
def sym_solved(ds):
    e=tuple(d*d for d in ds)
    return bound(e)==0 or bound(tuple(sorted(-prod(e)//a for a in e)))==0

forbid=set(known_nonsym)
raw={}
for odd in (0,1):
    ds=tuple(range(2-odd,57,2))
    bad=set()
    for d in combinations(ds,3):
        g=gcd(*d)
        if sym_solved(tuple(v//g for v in d)):
            bad.add(d)
            forbid.add(shape(tuple(sorted(s*v for v in d for s in (-1,1)))))
    raw[odd]=bad
# Exactly the same 2,201 symmetric shapes for which all slopes were
# pulled back and their square ratios checked in turns 11 and 12.
assert len(forbid-known_nonsym)==2201

span={4:4,5:7,6:12,7:15,8:22,9:26,10:35}
@lru_cache(maxsize=180000)
def cached_shape(s): return shape(s)
bases=[]
codes=[]
for odd in (0,1):
    ds=tuple(range(2-odd,57,2))
    counts=Counter()
    for d in combinations(ds,5):
        counts["total"]+=1
        if any(t in raw[odd] for t in combinations(d,3)): continue
        counts["centered sieve"]+=1
        xs=tuple(sorted((d[-1]+s*v)//2 for v in d for s in (-1,1)))
        if any(xs[j+k-1]-xs[j]<w for k,w in span.items() for j in range(11-k)): continue
        m=sum(1<<x for x in xs)
        if any(m&(m>>k)&(m>>(2*k))&(m>>(3*k)) for k in range(1,xs[-1]//3+1)): continue
        if m&(m>>2)&(m>>13)&(m>>22)&(m>>33)&(m>>35): continue
        counts["short constraints"]+=1
        if any(cached_shape(s) in forbid for s in combinations(xs,6)): continue
        bases.append(xs)
        codes.append((odd<<28)|sum(1<<((v-2+odd)//2) for v in d))
        counts["all known sextets"]+=1
    print("parity",odd,"exact ten-hit base counts",dict(counts),flush=True)

# Encode survivors for an independent certificate pass without rerunning
# the elliptic catalogue. Low 28 bits specify the five radii; bit 28
# chooses odd radii 1,3,...,55 instead of even radii 2,4,...,56.
packed=b85encode(compress(b"".join(pack("<I",z) for z in sorted(codes)),9)).decode()
print("base count",len(codes),"compressed characters",len(packed))
if len(packed)<=12000: print("BASE85",packed,flush=True)

inc=defaultdict(set)
for j,xs in enumerate(bases):
    for s in combinations(xs,6):
        I=cached_shape(s)
        if I[-1]<=28: inc[I].add(j)
print("distinct short target sextets",len(inc),"highest raw coverage",
      sorted(((len(v),I) for I,v in inc.items()),reverse=True)[:6],flush=True)

def model(I):
    K=prod(I[1:])
    a=sorted(-K//i for i in I[1:])
    r=a[0]
    h=prod(int(p)**(int(v)//2) for p,v in factorint(gcd(*(x-r for x in a))).items())
    return tuple((x-r)//(h*h) for x in a),F(-r,h*h),F(K*K,h**5)

def prospective(e,x0,y0):
    for p in primerange(7,74):
        if len({v%p for v in e})!=5 or (x0.denominator*y0.denominator*y0.numerator)%p==0: continue
        squares={i*i%p for i in range(1,p)}
        a=x0.numerator*pow(x0.denominator,-1,p)%p
        anchor=tuple((a-r)%p in squares for r in e)
        if all(anchor): continue
        for x in range(p):
            if x==a: continue
            b=[(x-r)%p for r in e]
            if 0 in b: b[b.index(0)]=prod(t for t in b if t)%p
            if tuple(t in squares for t in b)==anchor: break
        else: return p
    return None

left=set(range(len(bases)))
provisional=[]
hist=Counter()
# Re-evaluate the exact maximum residual coverage lazily with a heap.
import heapq
queue=[(-len(v),I[-1],I) for I,v in inc.items()]
heapq.heapify(queue)
while left and queue and sum(hist.values())<2000:
    neg,spanI,I=heapq.heappop(queue)
    n=len(inc[I]&left)
    if not n: continue
    if -neg!=n:
        heapq.heappush(queue,(-n,spanI,I))
        continue
    e,x0,y0=model(I)
    ub=bound(e)
    hist[ub]+=1
    if ub>1: continue
    p=prospective(e,x0,y0)
    if p is None: continue
    provisional.append((I,n,p))
    left-=inc[I]
print("rank bounds tested",sorted(hist.items()),"provisionally covered",len(bases)-len(left),
      "bases without a selected target",len(left),"selected sextets",len(provisional))
print("first 25 prospective certificates (I, new base count, prime)",provisional[:25])
print("unresolved base examples",[bases[j] for j in sorted(left)[:5]])
print("No masks removed by these prospective certificates.")
```
