```python
from itertools import combinations, combinations_with_replacement
from functools import lru_cache
from collections import Counter
from math import gcd
import numpy as np
from sympy import Matrix

# Project to the six width coordinates (a,u-v,v,b,w-z,z).
# Use the four-summand Horn inequalities for a scalar sum L*I_6.
# Compute the required Grassmannian top intersections by the LR rule.
@lru_cache(None)
def lr(A,B,C):
    if sum(A)+sum(B)!=sum(C) or any(x>y for x,y in zip(A,C)):
        return 0
    cells = [(i,j) for i in range(len(C)) for j in range(C[i]-1,A[i]-1,-1)]
    val, used = {}, [0]*len(B)
    def rec(k):
        if k==len(cells):
            return 1
        i,j = cells[k]
        ans = 0
        for t in range(val.get((i-1,j),-1)+1, val.get((i,j+1),len(B)-1)+1):
            if used[t]>=B[t] or (t and used[t]>=used[t-1]):
                continue
            used[t]+=1
            val[i,j]=t
            ans+=rec(k+1)
            used[t]-=1
            del val[i,j]
        return ans
    return rec(0)

horn = []
for r in range(1,6):
    subsets = list(combinations(range(6),r))
    parts = [tuple(6-r+j-i for j,i in enumerate(I)) for I in subsets]
    pair = {}
    for i,A in enumerate(parts):
        for j,B in enumerate(parts):
            for C in parts:
                if lr(A,B,C):
                    pair.setdefault(C,[]).append((i,j))
    ijkn = [(i,j,k,n) for C,P in pair.items()
            for i,j in P for k,n in pair[tuple(6-r-x for x in reversed(C))]]
    H = np.array([[sum(i<h for i in I) for h in range(7)] for I in subsets])
    horn.append((r, H[np.array(ijkn)]))

def primitive(x):
    g = gcd(*x)
    return tuple(y//g for y in x) if g else tuple(x)

def projected(p,q,s,t):
    heights = (2,p,p+q,2,s,s+t)
    cols = (0,1,1,2,3,3)
    # sum of selected eigenvalues <= r*L; 6L = heights dot widths.
    cand = set()
    for r,H in horn:
        arr = r*np.array(heights)-6*H[:,cols,heights]
        cand.update(primitive(row) for row in np.unique(arr,axis=0).tolist() if min(row)<0)
    # Orthant makes componentwise weaker inequalities redundant.
    rows = []
    for row in sorted(cand,key=lambda x:(sum(x),x)):
        if not any(all(v<=w for v,w in zip(old,row)) for old in rows):
            rows.append(row)
    return heights,rows

def dot(a,b):
    return sum(x*y for x,y in zip(a,b))

def extreme(rows):
    # Exact double description. Rays span an extreme 2-face iff no third
    # ray lies on all facets shared by the pair.
    rays = {tuple(int(k==i) for k in range(6)):63^(1<<i) for i in range(6)}
    for t,row in enumerate(rows,6):
        vals = {x:dot(x,row) for x in rays}
        pos = [x for x,v in vals.items() if v>0]
        neg = [x for x,v in vals.items() if v<0]
        new = {x:m|((1<<t) if vals[x]==0 else 0)
               for x,m in rays.items() if vals[x]>=0}
        for x in pos:
            for y in neg:
                common = rays[x]&rays[y]
                if any(m&common==common for z,m in rays.items() if z!=x and z!=y):
                    continue
                z = primitive([vals[x]*v-vals[y]*u for u,v in zip(x,y)])
                new[z] = common|(1<<t)
        rays = new
    return rays

def triang(rays,normals):
    # Pulling triangulation using exact face incidences, not Qhull.
    R = list(rays)
    masks = set(sum(1<<j for j,x in enumerate(R) if dot(x,row)==0) for row in normals)
    @lru_cache(None)
    def rec(face):
        apex = face & -face
        if face==apex:
            return (face,)
        cuts = sorted({face&m for m in masks if 0<(face&m)<face},
                      key=int.bit_count,reverse=True)
        facets = []
        for f in cuts:
            if not any(f&g==f for g in facets):
                facets.append(f)
        return tuple(apex|s for f in facets if not f&apex for s in rec(f))
    return rec((1<<len(R))-1)

types = [(p,h-p) for h in (3,4,5) for p in range(1,h)]
eye = [tuple(int(k==i) for k in range(6)) for i in range(6)]
print("Grassmannian top-intersection quadruples by rank:",[len(H) for _,H in horn])
hist = Counter()
largest = []
total = 0
for P,Q in combinations_with_replacement(types,2):
    heights,rows = projected(*P,*Q)
    rays = extreme(rows)
    sims = triang(rays,eye+rows)
    R = [tuple(v*(6//gcd(6,dot(heights,x))) for v in x) for x in rays]
    bound=mass=0
    for sim in sims:
        U = [R[j] for j in range(len(R)) if sim>>j&1]
        z = tuple(map(sum,zip(*U)))
        bound = max(bound,z[0],z[1]+z[2],z[3],z[4]+z[5])
        if len(U)==6:
            # Fundamental parallelepiped points in the integral trace lattice.
            det = abs(int(Matrix(U).det(method="domain-ge")))
            assert det and det%(6//gcd(6,*heights))==0
            mass += det//(6//gcd(6,*heights))
    hist[bound]+=1
    largest.append((mass,bound,P,Q,len(R),len(sims)))
    total+=mass
print("Width bound for positive fundamental representatives, by type count:",sorted(hist.items()))
print("Total full-dimensional simplex lattice indices:",total)
print("Largest (index sum, cutoff, types, n_rays, n_simplices):",sorted(largest,reverse=True)[:8])
```
