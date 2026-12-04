```python
from itertools import product, permutations, combinations
from math import gcd
from collections import Counter
from functools import reduce
from time import monotonic

def prim(v):
    g = gcd(*v)
    if next(i for i in v if i) < 0:
        g = -g
    return tuple(i//g for i in v)

def cross(p,q):
    a,b,c=p; x,y,z=q
    return prim((b*z-c*y,c*x-a*z,a*y-b*x))

def bits(m):
    while m:
        v=m&-m
        yield v.bit_length()-1
        m-=v

P=sorted({prim(v) for v in product(range(-2,3),repeat=3) if any(v)})
n=len(P); E=(1<<n)-1
F={}
for i,j in combinations(range(n),2):
    k=cross(P[i],P[j])
    F[k]=F.get(k,0)|(1<<i)|(1<<j)
L=list(F.values())
pair=[[0]*n for _ in P]
adj=[0]*n
for f in L:
    for i,j in combinations(bits(f),2):
        pair[i][j]=pair[j][i]=f
        if f.bit_count()>=3:
            adj[i]|=1<<j; adj[j]|=1<<i
G={tuple(P.index(prim(tuple(s[j]*v[perm[j]] for j in range(3)))) for v in P)
   for perm in permutations(range(3)) for s in product((-1,1),repeat=3)}
# A color class is a clique of rich pairs, even when h lies on their line.
# Grow one representative of each orbit; no coordinate search or SAT cutoff.
def next_level(prev):
    seen=set()
    for R in prev:
        opts=reduce(int.__and__,(adj[i] for i in bits(R)),E)&~R
        for i in bits(opts):
            m=R|(1<<i)
            if m not in seen:
                ids=tuple(bits(m))
                seen.update(sum(1<<g[j] for j in ids) for g in G)
                yield m

def core_search(R):
    a=R.bit_count(); Ri=tuple(bits(R))
    sec=tuple({pair[i][j] for i,j in combinations(Ri,2)})
    if len(sec)<a: return
    # h and the blues exact-cover the red secants. No blue is allowed to
    # miss all secants here: this test is expressly for relative cores.
    cand=reduce(int.__or__,sec,0)&~R
    if any(not(f&~R) for f in sec): return
    for h in bits(E^R):
        H=1<<h
        forbidden=reduce(int.__or__,(pair[h][i] for i in Ri),0)
        allowed=cand&~forbidden
        terms=[f&allowed for f in sec if not(f&H)]
        if len(terms)<a or any(not f for f in terms): continue
        # A blue pair spans either a line through h, or a line with
        # exactly one red. Red safety is checked explicitly at the leaf.
        good={}
        for i in bits(allowed):
            good[i]=sum(1<<j for j in bits(allowed) if i!=j and
                        ((pair[i][j]&H) or (pair[i][j]&R).bit_count()==1))
        def rec(B,left,terms):
            if B.bit_count()+len(terms)<a: return
            if not terms:
                witness=0
                for i,j in combinations(bits(B),2):
                    if not pair[i][j]&H: witness|=pair[i][j]&R
                if witness==R: yield h,B
                return
            t=min((f&left for f in terms),key=int.bit_count)
            for i in bits(t):
                v=1<<i
                rest=[f for f in terms if not(f&v)]
                ban=reduce(int.__or__,(f for f in terms if f&v),0)
                yield from rec(B|v,left&good[i]&~ban,rest)
        yield from rec(0,allowed,terms)

start=monotonic()
print("box",n,"group",len(G),"flats",dict(Counter(f.bit_count() for f in L)),flush=True)
level=[0]
for a in range(1, n//2+1):
    level=list(next_level(level))
    print("smaller color size",a,"rich-clique orbits",len(level),flush=True)
    if not level: break
    if a<4: continue
    tally=Counter()
    for R in level:
        for h,B in core_search(R):
            tally[B.bit_count()]+=1
            if tally[B.bit_count()]<=2:
                print("relative core",P[h],[P[i] for i in bits(R)],[P[i] for i in bits(B)],flush=True)
    print("completed",a,"cores by larger color size",dict(tally),"elapsed",round(monotonic()-start,1),flush=True)
    if monotonic()-start>205: break
```
