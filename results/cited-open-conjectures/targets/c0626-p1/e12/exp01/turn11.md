```python
from itertools import product, combinations
from functools import lru_cache
from collections import Counter
from math import comb

# Audit all raw profiles, including the four excluded in earlier work and
# the single-layer case. Try to avoid reliance on high-rank cap enumeration:
# within a residual layer certify sumset sizes from small caps or a simplex.
points = {}
for d in range(4):
    V = list(product(range(3), repeat=d))
    ix = {v:i for i,v in enumerate(V)}
    plus = [[ix[tuple((a+b)%3 for a,b in zip(u,v))] for v in V] for u in V]
    neg = [ix[tuple(-x%3 for x in u)] for u in V]
    basis = [0]+[ix[tuple(int(i==j) for j in range(d))] for i in range(d)]
    def dpadd(dp,x):
        return [s|{plus[x][a] for a in t}
                for s,t in zip(dp+[set()],[set()]+dp)]
    def enum(S,ban,lo,dp):
        key = (len(S),d)
        sizes = tuple(map(len,dp))
        points[key] = tuple(map(min,zip(points.get(key,sizes),sizes)))
        for x in range(lo,len(V)):
            if x not in ban:
                enum(S+[x],ban|{x}|{neg[plus[x][a]] for a in S},x+1,dpadd(dp,x))
    dp = [{0}]
    for x in basis: dp = dpadd(dp,x)
    enum(basis,set(basis)|{neg[plus[a][b]] for a,b in combinations(basis,2)},0,dp)
points[0,0]=(1,)
assert max(n for n,r in points if r==3)==9

@lru_cache(None)
def layer(n,j,dim):
    z=[]
    for r in range(dim+1):
        if (n,r) in points:
            z.append((points[n,r][j],r if 0<j<n else 0))
        elif r>=4 and r<n:
            L=max(comb(r+1,i) for i in range(max(0,j-n+r+1),min(j,r+1)+1))
            z.append((L,r if 0<j<n else 0))
    return (min(v for v,r in z),min(r for v,r in z))

@lru_cache(None)
def addbound(parts,dim):
    return min((1+sum(max(1+max(0,r-b),(v+h-1)//h)-1 for v,r in parts))*h
               for b in range(dim+1) for h in [3**b])

def sz(p,k,dim):
    return addbound(tuple(sorted(layer(n,j,dim) for n,j in zip(p,k))),dim)

def triples(n):
    return [(x,y,n-x-y) for x in range(n+1) for y in range(n-x+1)]

# Center of the cube on m disjoint pairs is sum of all remaining terms
# in F3. Hence q(required residual sum) = -sum(remaining layer labels).
caps={4:(7,11),5:(3,1),6:(1,0)}
bad={}
for m,(c8,c7) in caps.items():
    n=16-2*m; bad[m]=set()
    for p in triples(n):
        best=[0,0]
        for k in product(*(range(v+1) for v in p)):
            j=sum(k)+m
            if j in (7,8) and (p[1]-p[2]+k[1]-k[2])%3==0:
                best[8-j]=max(best[8-j],sz(p,k,6))
        if best[0]<=c8 and best[1]<=c7: bad[m].add(p)
    print("m",m,"residual profiles left by Kneser/simplex bounds:",sorted(bad[m]))

# Try every polymatroid rank function on the three layers. Only the
# within-layer span s matters here, so no relation to W's affine rank
# has to be assumed. The dimension is at most 6 inside H.
def minrank(n):
    return next(i for i,v in enumerate((1,2,4,9,20)) if n<=v)
profiles=[p for p in triples(16) if p[1]>=p[2] and (p[1]-p[2])%3==0]
openstates=[]
killed=Counter()
for p in profiles:
    qs=[]
    for q in product(*(range(v//2+1) for v in p)):
        m=sum(q)
        if m not in caps: continue
        rem=tuple(x-2*y for x,y in zip(p,q))
        if rem in bad[m]: continue
        qs.append(tuple(sum(q[i] for i in range(3) if j>>i&1) for j in range(8)))
    for s in range(4,7):
        for x,y,z in product(*(range(minrank(v),min(s,max(0,v-1))+1) for v in p)):
            for xy,xz,yz in product(range(max(x,y),min(s,x+y)+1),
                                    range(max(x,z),min(s,x+z)+1),
                                    range(max(y,z),min(s,y+z)+1)):
                D=(0,x,y,xy,z,xz,yz,s)
                if any(D[i]+D[j]<D[i|j]+D[i&j] for i in range(8) for j in range(i)): continue
                if any(all(u<=v for u,v in zip(q,D)) for q in qs): killed[s]+=1
                else: openstates.append((p,D))
print("All raw profiles:",len(profiles),"killed rank functions by s:",dict(killed))
print("Remaining (profile,s) multiplicities:",sorted(Counter((p,d[-1]) for p,d in openstates).items()))

# For s<=3 verify EVERY possible raw profile directly.
for p in profiles:
    if max(p)>9: continue
    L=max(sz(p,k,3) for k in triples(8)
          if all(i<=v for i,v in zip(k,p)) and (k[1]-k[2])%3==0)
    assert L>23,(p,L)
print("All attainable s<=3 profiles excluded by >23 distinct balanced eight-sums.")

# Independent short rank-four certificate for the exceptional 13-layer:
# every rank-four cut has three layers in a common three-space. If a
# cut has no certificate >54, bound its pair-incidence contribution.
# This uses ALL cuts, not an assumption about a chosen heaviest one.
cuts=[]
for p in triples(13):
    if not (9>=p[0]>=p[1]>=p[2]): continue
    z=[0,0,0]
    for k in triples(5):
        if all(i<=v for i,v in zip(k,p)):
            q=(k[1]-k[2])%3
            z[q]=max(z[q],sz(p,k,3))
    if sum(z)<=54: cuts.append((p,sum(z),sum(comb(v,2) for v in p)))
print("All cuts not forcing >54 five-sums (profile, bound, pair count):",cuts)
print("Pair incidence upper bound if all cuts fail:",40*max(e[2] for e in cuts),
      "exact required:",13*comb(13,2))
assert 40*max(e[2] for e in cuts)<13*comb(13,2)
```
