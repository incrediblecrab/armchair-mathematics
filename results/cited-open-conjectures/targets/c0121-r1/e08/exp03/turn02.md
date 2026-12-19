```python
from collections import Counter, defaultdict
from functools import cache
from fractions import Fraction
from itertools import combinations, product
from operator import add, sub
from sympy import zeros

# A branched test of the same exclusion: the dual tree has two adjacent
# trivalent vertices, so a single global consecutive-ones ordering is not assumed.
T = ((0,2),(2,4),(4,6),(0,6),(0,4),(6,8))
n, N = len(T), 9
edge = lambda a,b: (min(a,b),max(a,b))
boundary = {edge(i,(i+1)%N) for i in range(N)}
sides = boundary | set(T)
diags = tuple(d for d in combinations(range(N),2) if d not in boundary)
tri = [((a,b),(b,c),(a,c)) for a,b,c in combinations(range(N),3)
       if {(a,b),(b,c),(a,c)} <= sides]
inc = [[i for i,t in enumerate(tri) if e in t] for e in T]
assert all(len(z)==2 for z in inc)
local = [tuple(T.index(e) for e in t if e in T) for t in tri]
branch = [i for i,z in enumerate(local) if len(z)==3]
assert len(branch)==2 and any(set(z)==set(branch) for z in inc)
B = zeros(n)
for t in tri:
    for e,f in zip(t,t[1:]+t[:1]):
        if e in T and f in T:
            i,j = T.index(e),T.index(f)
            B[i,j] += 1
            B[j,i] -= 1
assert B.det()==1
I = [[int(v) for v in row] for row in B.inv().tolist()]

def crosses(d,e):
    a,b=d
    u,v=e
    return a<u<b<v or u<a<v<b

def route(d):
    return sum(1<<j for j,e in enumerate(T) if crosses(d,e))

adj = defaultdict(list)
for j,(u,v) in enumerate(inc):
    adj[u].append((v,j))
    adj[v].append((u,j))

def walk(start,u,prev,p):
    if start<u:
        yield p
    for v,j in adj[u]:
        if v!=prev:
            yield from walk(start,v,u,p | (1<<j))

paths = sorted(p for u in range(len(tri)) for p in walk(u,u,-1,0))
assert len(set(paths))==len(paths)==21
all_or = (1<<(1<<n))-1
allowed,turns = {},{}
for p in [0]+paths:
    L = []
    for i,es in enumerate(local):
        through = [j for j in es if p>>j&1]
        assert len(through)<=2
        if len(through)==2:
            L.append((i,*through))
    turns[p] = frozenset(L)
    allowed[p] = sum(1<<o for o in range(1<<n)
                     if all((inc[j][o>>j&1]==i)!=(inc[k][o>>k&1]==i)
                            for i,j,k in L))

z = (0,)*n
unit = [tuple(int(i==j) for i in range(n)) for j in range(n)]

def mul(P,Q):
    R=Counter()
    for a,c in P.items():
        for b,d in Q.items():
            R[tuple(map(add,a,b))] += c*d
    return R

@cache
def pto(d):
    if d in boundary:
        return {z:1}
    if d in T:
        return {unit[T.index(d)]:1}
    a,b=d
    u,v=next((u,v) for u,v in T if crosses(d,(u,v))
             and {edge(a,u),edge(a,v)}<=sides)
    R=mul(pto(edge(a,u)),pto(edge(b,v)))
    R.update(mul(pto(edge(a,v)),pto(edge(b,u))))
    return {tuple(map(sub,e,unit[T.index((u,v))])):c for e,c in R.items()}

for d in diags:
    p=route(d)
    P=pto(d)
    assert p in allowed and set(P.values())=={1}
    raw=[tuple(sum(a*b for a,b in zip(row,e)) for row in I) for e in P]
    low=tuple(map(min,zip(*raw)))
    H={tuple(map(sub,x,low)) for x in raw}
    order=[]
    for _,j,k in turns[p]:
        pairs={(h[j],h[k]) for h in H}
        assert pairs in ({(0,0),(0,1),(1,1)},{(0,0),(1,0),(1,1)})
        order.append((j,k) if (0,1) in pairs else (k,j))
    predicted={h for h in product(*[(0,1) if p>>i&1 else (0,) for i in range(n)])
               if all(h[j]<=h[k] for j,k in order)}
    assert H==predicted,(d,H,predicted)
print("Branched seed",T,"det(B)=1; direct Ptolemy confirms the height model for",
      len(diags),"diagonals,",sum(len(pto(d)) for d in diags),"terms",flush=True)

# Check the signing lemma directly, independently of Laurent multiplication.
# Exhaust every multiset of <=8 jointly directed paths with even edge totals.
pc=[sum(16**j for j in range(n) if p>>j&1) for p in paths]
balanced=Counter()
largest_center=0
def signing_test(first,orient,parity,cols):
    global largest_center
    if parity==0:
        sums=[0]
        for c in cols:
            sums += [v+c for v in sums]
        H=Counter(sums)
        center=sum(cols)//2
        v=H[center]
        assert v and v==max(H.values()),(cols,center,H)
        balanced[len(cols)]+=1
        largest_center=max(largest_center,v)
    if len(cols)<8:
        for i in range(first,len(paths)):
            o=orient & allowed[paths[i]]
            if o:
                signing_test(i,o,parity^paths[i],cols+(pc[i],))
signing_test(0,all_or,0,())
print("Even-total directed run multisets by column count:",sorted(balanced.items()),
      "; largest balanced-signing count",largest_center,flush=True)

@cache
def triangulations(a,b):
    if b-a<=1:
        return ((),)
    return tuple(tuple(sorted(L+R+tuple(e for e in ((a,k),(k,b)) if e not in boundary)))
                 for k in range(a+1,b) for L in triangulations(a,k)
                 for R in triangulations(k,b))

clusters=triangulations(0,N-1)
assert len(set(clusters))==len(clusters)==429
good=[]
profiles=Counter()
for C in clusters:
    assert len(C)==n
    used=frozenset().union(*(turns[route(d)] for d in C))
    profile=tuple(sum(i==v for i,_,_ in used) for v in branch)
    o=all_or
    for d in C:
        o &= allowed[route(d)]
    assert bool(o)==(max(profile)<=2),(C,profile,o)
    if o:
        good.append((C,profile))
        profiles[profile]+=1
print("Turn criterion agrees with exhaustive orientation search for all 429 clusters;",
      "admitted profiles and counts",sorted(profiles.items()),flush=True)

# Linear packing commutes with exponent addition. The bounds below ensure
# injectivity and that +/- a unit never carries into another coordinate.
w=7
step=[1<<(w*j) for j in range(n)]
offset=64*sum(step)
def pack(e):
    return sum(a*s for a,s in zip(e,step))
def unpack(k):
    return tuple((((k+offset)>>(w*j))&127)-64 for j in range(n))
factor={d:tuple(pack(e) for e in pto(d)) for d in diags}
bound=max(abs(a) for d in diags for e in pto(d) for a in e)
assert 8*bound+1<64

stats=Counter()
best=None
def check(C,profile,repeated):
    global best
    P={0:1}
    copies=list(C)+([repeated]*2 if repeated is not None else [])
    for d in sorted(copies,key=lambda d:len(factor[d])):
        Q=defaultdict(int)
        for k,c in P.items():
            for e in factor[d]:
                Q[k+e]+=c
        P=dict(Q)
    stats["monomials"]+=1
    stats["Laurent terms"]+=len(P)
    for j,s in enumerate(step):
        masks={}
        def fullrow(off):
            mask=masks[off]
            lo=(mask&-mask).bit_length()-1
            hi=mask.bit_length()-1
            return (j+1,unpack(off+64*s)[:j]+unpack(off+64*s)[j+1:],
                    lo-64,tuple(P.get(off+t*s,0) for t in range(lo,hi+1)))
        candidate=None
        for k,c in P.items():
            t=((k+offset)>>(w*j))&127
            off=k-t*s
            masks[off]=masks.get(off,0)|(1<<t)
            l,r=P.get(k-s,0),P.get(k+s,0)
            if l and r:
                stats["interior positions"]+=1
                a,b=c*c,l*r
                if a<b:
                    raise AssertionError(("LC failure",T,C,repeated,j+1,unpack(k),l,c,r))
                if profile==(2,2) and (best is None or a*best[1]<best[0]*b):
                    best=(a,b,C,repeated,unpack(k),None)
                    candidate=off
        if candidate is not None:
            best=best[:-1]+(fullrow(candidate),)
        stats["nonempty rows"]+=len(masks)
        for off,mask in masks.items():
            if mask & (mask+(mask&-mask)):
                raise AssertionError(("internal zero",T,C,repeated,fullrow(off)))
            stats["maximum row length"]=max(stats["maximum row length"],mask.bit_count())

# Every admitted target triangulation, squarefree and with its longest
# noninitial factor cubed (ties resolved by polygon endpoint order).
for C,profile in good:
    check(C,profile,None)
    if any(d not in T for d in C):
        d=min((d for d in C if d not in T),key=lambda d:(-route(d).bit_count(),d))
        check(C,profile,d)
print("Exhaustive Ptolemy products for these monomials:",dict(stats))
if best:
    a,b,C,d,e,row=best
    print("Minimum among products using two turns at BOTH branch triangles:",
          Fraction(a,b),"; target",C,"cubed factor",d,"midpoint exponent",e,
          "; (1-based direction, other exponents, first q, full row)",row)
```
