```python
import itertools, math
from collections import Counter, defaultdict
from functools import lru_cache
import numpy as np
from sympy import Poly, Symbol, Rational
from fractions import Fraction as Q

# Bivariate response H(s,t), grouping inputs by the sign chosen for
# their derivative. A cubic has no interior bubble: its four edge
# polynomials uniquely determine it. Pad cubic gates to 12 variables.
def C(n,k):
    return math.comb(n,k) if 0<=k<=n else 0

@lru_cache(None)
def profiles(n):
    ans=set()
    for a,b,i,j in itertools.product(range(2),range(2),range(n+1),range(n+1)):
        u,v=(1-2*a)*i,(2*b-1)*j
        z=v+u-2*(b-a)
        h=(a,u,b-a-u-z,z)
        if any(h[n+1:]): continue
        if all(0<=sum(c*C(n-i,k-i) for i,c in enumerate(h) if i<=n)<=C(n,k)
               for k in range(n+1)):
            ans.add(h)
    return ans

@lru_cache(None)
def pairs(n):
    out=defaultdict(list)
    for A in profiles(n):
        for E in profiles(n):
            if A[3]==E[3]:
                out[(A[0],sum(A),E[0],sum(E))].append((A,E))
    return out

m=Symbol('p')
@lru_cache(None)
def roots(h):
    c=list(h); c[1]-=1
    if not any(c): return None
    ans=[]
    for (a,b),_ in Poly.from_list(c[::-1],gens=m).intervals(eps=Rational(1,2**38)):
        a,b=Q(a),Q(b)
        if 0<a<=b<1: ans.append((a,b))
        else: assert b<=0 or a>=1
    return tuple(ans)

@lru_cache(None)
def bound(h,G):
    rs=roots(h)
    if rs==(): return Q(0),None
    u,v,z=G
    if rs is None:
        crit=[Q(0),Q(1)]
        if z and 0<Q(-v,2*z)<1: crit.append(Q(-v,2*z))
        return max((abs(u+v*p+z*p*p),(p,p)) for p in crit)
    return max((max(abs(u+v*(i+j)/2+z*i*j) for i,j in ((a,a),(a,b),(b,b))),
                (a,b)) for a,b in rs)

terms=[(0,0),(1,0),(2,0),(3,0),(0,1),(0,2),(0,3),(1,1),(2,1),(1,2)]
def rowmat(j,k):
    return np.array([[C(j-a,u-a)*C(k-b,v-b) if a<=j and b<=k else 0
                      for a,b in terms] for u,v in itertools.product(range(j+1),range(k+1))])
stats=Counter(); best=(Q(0),None); hits=[]; list_seen=set()
for j in range(7):
    k=12-j
    R=rowmat(j,k); cap=R[:,0]
    for corners,pp in pairs(j).items():
        a,l,r,b=corners
        for (A,E),(B,D) in itertools.product(pp,pairs(k)[a,r,l,b]):
            s=E[2]-A[2]; t=D[2]-B[2]; u=b-l-r+a-s-t
            # mixed coefficients are u*s1*t1 + s*s1^2*t1 + t*s1*t1^2.
            h=(a,A[1]+B[1],A[2]+B[2]+u,A[3]+B[3]+s+t)
            if h not in profiles(12) or roots(h)==(): continue
            G=(A[1]-B[1],2*(A[2]-B[2]),3*(A[3]-B[3])+s-t)
            co=(*A,*B[1:],u,s,t)
            if any(c and (x>j or y>k) for (x,y),c in zip(terms,co)): continue
            # At the unbiased point all cubic Boolean gates obey signed L <= 3/2.
            if abs(4*G[0]+2*G[1]+G[2])>6: continue
            N=R@co
            if (N<0).any() or (N>cap).any(): continue
            stats['admissible']+=1
            ub,iv=bound(h,G)
            if ub>best[0]: best=ub,(j,co,h,G,iv)
            if ub*ub>3:
                stats['relaxed hits']+=1
                key=(co,h,G)
                if key not in list_seen:
                    hits.append((float(ub),j,co,h,G,iv)); list_seen.add(key)
    print("finished",j,k,dict(stats),flush=True)
print("maximum",float(best[0]),best)
print("distinct relaxed hits",len(hits),"; first by gain",sorted(hits,reverse=True)[:12])
```
