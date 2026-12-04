```python
from itertools import combinations_with_replacement, product
from functools import lru_cache
from fractions import Fraction
from time import monotonic
import numpy as np
from scipy.optimize import linprog

# Couple the endpoint stars even when a base move loses several blocks.
# Give a block of size b value g[b] >= 1, nonincreasing in b.
# Maximize total value over packs of ALL cardinalities; among ties minimize
# total size, then maximize the count profile lexicographically from size 1.
# Extend g constantly beyond s. All blocks of the optimum are minimal.
#
# For i in a block of size a>=2, let K list the sizes of all its blockers
# (external endpoint disagreements in direction i). Moving the base by i
# shrinks a to a-1. Drop the blockers, but repair ONE chosen blocker k by
# adding i to it: its new endpoint is exactly its original endpoint.
# Therefore gain g[a-1]-g[a] cannot exceed sum(g[b], b in K)-max(g[b+1]).
# Equality with >=2 blockers is impossible: the new pack has smaller total
# size. Equality with one blocker of size b>=a improves the lex profile.
#
# Let v[b] be the price of an exterior hit at a b-endpoint. Every allowed
# blocker multiset on an a-coordinate must cost at least u[a]. If
# a*u[a]-(s-a)*v[a] >= g[a] for a>=2, summing over the pack gives
# total value <= (#singletons)*(g[1]+(s-1)*v[1]). The initial m-pack
# has value >=m after shrinking it, and #singletons <=s.
start = monotonic()

@lru_cache(None)
def multisets(s, lim):
    return [K for k in range(1,lim+1)
            for K in combinations_with_replacement(range(1,s),k)]

def weights(s,g,den):
    # g is in units of 1/den, with g[s]=den.
    delta = [0,0]+[g[a-1]-g[a] for a in range(2,s+1)]
    lim = max(delta)//den+2
    if len(multisets(s,lim))>4000: return
    bysize = [[] for _ in range(s+1)]
    for K in multisets(s,lim):
        cost = sum(g[b] for b in K)-max(g[b+1] for b in K)
        for a in range(2,s+1):
            if cost>delta[a] or (cost==delta[a] and len(K)==1 and K[0]<a):
                # Supersets add nonnegative prices; retain minimal multisets.
                if any(all(L.count(b)<=K.count(b) for b in set(L))
                       for L in bysize[a]): continue
                bysize[a].append(K)
    # Every multiset of length lim is allowed (cost >= (lim-1)*den).
    # Larger K therefore contains an already-tested submultiset.
    A,rhs=[],[]
    for a in range(2,s+1):
        for K in bysize[a]:
            row=[0]*(s-1)
            if a<s: row[a-1] += s-a
            for b in K: row[b-1] -= a
            A.append(row); rhs.append(-g[a])
    res=linprog([1]+[0]*(s-2),A_ub=A,b_ub=rhs,bounds=(0,None),method='highs')
    if not res.success: return
    v=[Fraction(float(x)).limit_denominator(10**5) for x in res.x]
    if not all(x>=0 for x in v): return
    if any(sum(c*x for c,x in zip(row,v))>b for row,b in zip(A,rhs)): return
    C=(g[1]+(s-1)*v[0])/den
    return C*s,[x/den for x in v],bysize

for s in (3,4,5,6,7,8):
    best = None
    tested=0
    def candidates():
        # Include flat utilities with lexicographic ties, and utilities
        # giving a bonus for smaller blocks at several scales.
        for den in (1,2,4,8):
            yield den,(0,)+(den,)*s
            for width in range(1,min(4,s-1)+1):
                for jumps in product(range(1,5),repeat=width):
                    if sum(jumps)>3*den or any(jumps[i]<jumps[i+1]
                                               for i in range(width-1)): continue
                    g=[den]*(s+1)
                    for i in range(width,0,-1): g[i]=g[i+1]+jumps[i-1]
                    yield den,tuple(g)
    for den,g in candidates():
        if monotonic()-start>235: break
        tested+=1
        ans=weights(s,g,den)
        if ans and (best is None or ans[0]<best[0]):
            best=(ans[0],tuple(Fraction(t,den) for t in g[1:]),ans[1],ans[2])
    if best:
        bound,g,v,K=best
        print("s",s,"tested",tested,"EXACT bs upper",bound,"integer",int(bound),
              "g",list(map(str,g)),"hit prices",list(map(str,v)),flush=True)
        if s in (4,5):
            for a in range(2,s+1):
                print("  donor",a,"minimal blocker multisets",K[a],flush=True)
    else:
        print("s",s,"tested",tested,"no closing prices",flush=True)
    if monotonic()-start>235: break
```
