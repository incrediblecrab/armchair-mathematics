```python
from itertools import combinations, permutations, product
from functools import reduce
from fractions import Fraction
from math import gcd, lcm
import numpy as np
from scipy.optimize import linprog

# Test an exact local transfer criterion that could explain the sharp
# finite-depth palettes for arbitrary k,t. Normalize palette mass to 1.
# A signed edge of parity b and budget L bounds Pr[X_u xor X_v xor b] by L.
edges = list(combinations(range(4),2))
atoms = list(product((0,1), repeat=4))
perm = [[edges.index(tuple(sorted((p[u],p[v])))) for u,v in edges]
        for p in permutations(range(4))]
cycles = set()
for n in (3,4):
    for p in permutations(range(4),n):
        cycles.add(tuple(sorted(edges.index(tuple(sorted((p[i-1],p[i])))) for i in range(n))))

def primitive(v):
    g = reduce(gcd,v)
    return tuple(x//g for x in v)

def vertices(rows):
    # Homogeneous integer vertices of the box 0<=delta<=1/3, 0<=L<=2,
    # clipped exactly by rows. Facet incidences recognize adjacent vertices.
    dim=7
    V={}
    for b in product((0,1), repeat=dim):
        x=primitive((3,b[0],*(6*j for j in b[1:])))
        V[x]=sum(1<<(2*i+j) for i,j in enumerate(b))
    for j,row in enumerate(rows,2*dim):
        pts=list(V)
        val=[sum(a*b for a,b in zip(row,p)) for p in pts]
        pos=[i for i,v in enumerate(val) if v>0]
        neg=[i for i,v in enumerate(val) if v<0]
        bit=1<<j
        if not neg:
            for i,v in enumerate(val):
                if not v: V[pts[i]] |= bit
            continue
        masks=list(V.values())
        facets=[0]*j
        for i,m in enumerate(masks):
            while m:
                h=m&-m; m-=h
                facets[h.bit_length()-1] |= 1<<i
        W={p:(masks[i] | (0 if val[i] else bit)) for i,p in enumerate(pts) if val[i]>=0}
        cache={}
        for i in pos:
            for h in neg:
                m=masks[i]&masks[h]
                if m.bit_count()<dim-1: continue
                if m not in cache:
                    s=m; face=(1<<len(pts))-1
                    while s:
                        a=s&-s; s-=a
                        face &= facets[a.bit_length()-1]
                    cache[m]=face.bit_count()==2
                if cache[m]:
                    v=primitive(tuple(val[i]*b-val[h]*a for a,b in zip(pts[i],pts[h])))
                    W[v]=m|bit
        V=W
    return list(V)

def test(b):
    one,delta,*L=np.eye(8,dtype=int)
    rows=[L[i]-delta for i in range(6) if b[i]]
    odd=[c for c in cycles if sum(b[i] for i in c)%2]
    rows.extend(sum(L[i] for i in c)-one for c in sorted(odd))
    # If all four triangles are odd, signing is all-odd up to a cut switch.
    switch=next((s for s in atoms if all((1^s[u]^s[v])==p for (u,v),p in zip(edges,b))),None)
    if switch is not None:
        coeff=abs(2-sum(switch))
        rows.append(sum(L)-2*one-coeff*delta)
    V=vertices([tuple(map(int,r)) for r in rows])
    eq=np.array([[1]*16,*zip(*atoms)],dtype=int)
    ub=np.array([[a[u]^a[v]^p for a in atoms] for (u,v),p in zip(edges,b)],dtype=int)
    for v in V:
        den,d,*h=v
        rhs=np.array([2*den]+[den-d]*4)
        lim=2*np.array(h)
        res=linprog(np.zeros(16),A_ub=ub,b_ub=lim,A_eq=eq,b_eq=rhs,
                    bounds=(0,None),method="highs")
        if not res.success:
            print("local criterion insufficient:",b,"vertex",v,flush=True)
            return
        f=[Fraction(float(x)).limit_denominator(10000) for x in res.x]
        mul=lcm(*(x.denominator for x in f))
        exact=np.array([int(mul*x) for x in f],dtype=object)
        assert min(exact)>=0 and all(eq@exact==rhs*mul) and all(ub@exact<=lim*mul)
    print("verified signing",b,"odd cycles",len(odd),"K4 coefficient",
          None if switch is None else coeff,"vertices",len(V),flush=True)

for b in product((0,1),repeat=6):
    if b==min(tuple(b[i] for i in p) for p in perm):
        test(b)
```
