```python
from math import comb, factorial
from fractions import Fraction as Q
from functools import cache
from itertools import permutations
import numpy as np
from scipy.optimize import linprog

def prefix(v):
    a = [0]
    for x in v:
        a.append(a[-1]+x)
    return a

def decode(v,w,m):
    g = tuple((v>>(w*j)) & ((1<<w)-1) for j in range(m))
    assert v>>(w*m)==0
    return g

def families(r):
    w = (factorial(r)*2**r).bit_length()+2
    m = (r+1)//2
    un = ([1],[0])
    marks = {(c,k):([0],[0]) for c in range(2,r) for k in range(2)}
    for n in range(2,r+1):
        def parts(pair):
            D,A = pair
            return prefix(D),prefix([v+w for v,w in zip(D,A)])
        def extend(P,h):
            D,tot = P
            return tot[-1]-tot[h-1], D[h-1]<<w
        U = parts(un)
        ud,ua = map(list,zip(*(extend(U,h) for h in range(1,n+1))))
        if n==r-1:
            # Reverse: stable ascents with last value h become stable descents
            # with first value h. No endpoint restriction in this basis.
            rays = [decode(a+b,w,m) for a,b in zip(ud,ua)]
        new = {}
        for c in range(2,r):
            P = [parts(marks[c,k]) for k in range(n)]
            wt = comb(n-1,c-1) if n<r else 0
            for k in range(n+1):
                ds,asc = [],[]
                for h in range(1,n+1):
                    inside = h<=k
                    d,a = extend(P[k-inside],h)
                    ds.append(d+(wt*ud[h-1] if inside else 0))
                    asc.append(a+(wt*ua[h-1] if inside else 0))
                new[c,k] = ds,asc
        marks,un = new,(ud,ua)
    K = {}
    for (c,k),(D,A) in marks.items():
        total = 0
        for ell,v in enumerate(D,1):
            total += v
            if total:
                K[c,k,ell] = decode(total,w,m)
    return rays,K

# Form the full-dimensional cross section of the candidate positive cone.
# Qhull only nominates supporting facets. Primitive integer normals, support
# tests, failures, and signs below are exact. Positive membership is checked
# separately using a rational reconstruction of the LP's conic combination.
from scipy.spatial import ConvexHull
from sympy import Matrix, ilcm, igcd
from functools import reduce

def normals(rays):
    dim = len(rays[0])
    pts = np.array([[float(Q(x,sum(row))) for x in row[:-1]] for row in rays])
    faces = ConvexHull(pts).simplices
    N = set()
    for face in faces:
        basis = [rays[i] for i in face]
        ns = Matrix(basis).nullspace()
        if len(ns)!=1:
            continue
        v = ns[0]
        D = reduce(ilcm,[int(x.q) for x in v],1)
        n = tuple(int(D*x) for x in v)
        d = reduce(igcd,n,0)
        n = tuple(x//d for x in n)
        vals = [sum(x*y for x,y in zip(n,p)) for p in rays]
        if max(vals)<=0:
            n = tuple(-x for x in n)
            vals = [-x for x in vals]
        assert min(vals)>=0 and max(vals)>0
        N.add(n)
    return sorted(N)

for r in range(5,14):
    rays,K = families(r)
    N = normals(rays)
    violations = []
    for n in N:
        def score(g):
            return sum(x*y for x,y in zip(n,g))
        neg = [a for a,g in K.items() if score(g)<0]
        if neg:
            a = min(neg,key=lambda a:Q(score(K[a]),sum(K[a])))
            violations.append((len(neg),a,n,K[a],score(K[a])))
    print("r",r,"unrestricted stable-descent rays",len(rays),
          "distinct facet normals",len(N),"violated facets",len(violations),
          "example",violations[:1],flush=True)
    if violations:
        continue
    # Certify all memberships in this rank with exact rational linear algebra.
    R = np.asarray(rays,dtype=float).T
    scales = R.max(axis=1)
    mat = R/scales[:,None]
    @cache
    def inv(I):
        A = Matrix([rays[j] for j in I]).T
        if A.rank()!=len(I):
            return None
        return (A.T*A).inv()*A.T
    misses = []
    done = set()
    for a,g in K.items():
        if g in done:
            continue
        done.add(g)
        b = np.asarray(g,dtype=float)/scales
        res = linprog(np.ones(len(rays)),A_eq=mat,b_eq=b,bounds=(0,None),method="highs")
        if not res.success:
            misses.append(a)
            continue
        I = tuple(i for i,v in enumerate(res.x) if v>1e-8)
        L = inv(I)
        if L is None:
            misses.append(a)
            continue
        t = L*Matrix(g)
        if min(t)<0 or any(sum(t[j]*rays[i][k] for j,i in enumerate(I))!=g[k]
                            for k in range(len(g))):
            misses.append(a)
    print("verified rational positive-cone memberships",len(done)-len(misses),
          "unresolved",len(misses),misses[:2],flush=True)
```
