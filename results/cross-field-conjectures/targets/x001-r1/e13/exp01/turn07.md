```python
import os
os.environ["OPENBLAS_NUM_THREADS"] = os.environ["OMP_NUM_THREADS"] = "1"
from itertools import product, permutations, combinations, combinations_with_replacement
from collections import Counter
from functools import reduce
from math import gcd
import numpy as np
import sympy as sp

# Certify that the residue search did not miss another kind of nonjoint
# vertex. Enumerate the local (joint-coupling) polytope's possible facets
# by separating two FOUR-dimensional transportation-polytopes.
D=list(product(range(3),repeat=4))  # (A0,A1,B0,B1)
i,k,j,l=np.array(D).T
cycle=(i,j,k,l)
pp=list(permutations(range(3)))
def mask(b):
    return int.from_bytes(np.packbits(b,bitorder="little").tobytes(),"little")
families=[set(),set(),set()]
for a,b in product(range(2),repeat=2):
    for m,n in product(range(3),repeat=2):
        families[0].add(mask(~(((i,k)[a]==m)&((j,l)[b]==n))))
tri=[np.array(s) for s in product((-1,1),repeat=3) if abs(sum(s))==1]
for u,v,w,x in product(tri,repeat=4):
    if u[0]<0: continue
    families[1].add(mask(u[i]*(w[j]+x[l])+v[k]*(w[j]-x[l])==2))
for rel in product(pp,repeat=4):
    z=[np.array(p)[a] for p,a in zip(rel,cycle)]
    families[2].add(mask(sum((2+z[e]-z[(e+1)%4])%3 for e in range(4))==2))
facets=set.union(*families)
assert len(facets)==sum(map(len,families))
atoms=np.array([[int(s[e]==m and s[(e+1)%4]==n)
                 for e,m,n in product(range(4),range(3),range(3))]
                for s in zip(*cycle)])
def rank_at(b):
    return sp.Matrix(atoms[[h for h in range(81) if (b>>h)&1]].tolist()).to_DM().rank()
assert sp.Matrix(atoms.tolist()).to_DM().rank()==25
for group in families:
    # Each group is a physical relabeling orbit, so rank is invariant.
    assert rank_at(next(iter(group)))==24
print("Joint facets confirmed by tight-atom rank: positivity, binned CHSH, residue",
      [len(f) for f in families],flush=True)

# For fixed b, sum over B_b outcomes of 3x3 transportation tables with
# prescribed marginal columns P_0b[:,j], P_1b[:,j]. The achievable sums
# are exactly the possible joint tables of A0,A1. Locality iff the sets for
# b=0,1 intersect. Test support separation in a cost direction C; subtract
# row/column potentials to put the first row and column of C at zero.
def gauge(C):
    return C[1:,1:]-C[1:,:1]-C[:1,1:]+C[0,0]
def embed(x):
    C=np.zeros((3,3),dtype=int)
    C[1:,1:]=np.array(x).reshape(2,2)
    return C
def prim(x):
    g=gcd(*map(int,x))
    return tuple(int(a)//g for a in x)
def orient(x):
    return min(x,tuple(-a for a in x))
# Direction changes optimal transport bases only at zero circuit costs:
# the simple alternating 4- and 6-cycles of K_3,3.
planes=set()
for h in (2,3):
    for rows in permutations(range(3),h):
        for cols in permutations(range(3),h):
            c=np.zeros((3,3),dtype=int)
            for a in range(h):
                c[rows[a],cols[a]]+=1
                c[rows[a],cols[(a+1)%h]]-=1
            planes.add(orient(prim(c[1:,1:].ravel())))
planes=sorted(planes)
def det3(c):
    a,b,d=c
    return int(a@np.cross(b,d))
rays=set()
for comb in combinations(planes,3):
    c=np.array(comb)
    x=[(-1)**h*det3(np.delete(c,h,axis=1)) for h in range(4)]
    if any(x): rays.add(orient(prim(x)))
def rayclass(x):
    C=embed(x)
    return min(orient(prim(gauge(T[np.ix_(a,b)]).ravel()))
               for T in (C,C.T) for a in pp for b in pp)
classes=Counter(rayclass(x) for x in rays)
print("Circuit planes / unoriented chamber rays / ray orbits:",
      len(planes),len(rays),len(classes),flush=True)

# Every vertex of the lower transport dual potentials f_i+g_k <= C_ik
# is supported on a spanning tree. Upper-dual vertices follow by negation.
links=list(product(range(3),repeat=2))
trees=[]
for edges in combinations(links,5):
    seen={0}
    for _ in range(5):
        for a,b in edges:
            if a in seen: seen.add(3+b)
            if 3+b in seen: seen.add(a)
    if len(seen)==6: trees.append(edges)
assert len(trees)==81
def lower(C):
    result=set()
    for tree in trees:
        u=[0,None,None]; v=[None]*3
        for _ in range(5):
            for a,b in tree:
                if u[a] is not None: v[b]=int(C[a,b])-u[a]
                elif v[b] is not None: u[a]=int(C[a,b])-v[b]
        X=np.add.outer(u,v)
        if np.all(X<=C): result.add(tuple(X.ravel()))
    return [np.array(x).reshape(3,3) for x in sorted(result)]
known=sorted(facets,key=int.bit_count,reverse=True)
counts=Counter()
for x,mult in sorted(classes.items()):
    C=embed(x)
    L=lower(C); H=[-z for z in lower(-C)]
    # min_{table at b=0} <C,table> <= max_{table at b=1} <C,table>.
    # Select one dual vertex for each of the three outcomes, independently.
    # Independent relabelings of B0,B1 let us sort each triple of choices.
    checked=0
    for a in combinations_with_replacement(range(len(L)),3):
        left=np.stack([L[z] for z in a])[j,i,k]
        for b in combinations_with_replacement(range(len(H)),3):
            slack=np.stack([H[z] for z in b])[l,i,k]-left
            assert min(slack)>=0
            if max(slack)==0: continue
            tight=mask(slack==0)
            checked+=1
            if tight in facets:
                kind=next(n for n,f in enumerate(families) if tight in f)
                counts["matching known facet "+str(kind)]+=1
            else:
                # A proper subset cannot be the tight set of another facet.
                assert any((tight & ~v)==0 for v in known), (x,a,b,tight)
                counts["proper subface"]+=1
    print("ray",x,"orbit",mult,"dual vertices",len(L),len(H),
          "nontrivial sorted comparisons",checked,flush=True)
print("All possible separation facets accounted for:",dict(counts),flush=True)

# All unrestricted admissible nonjoint vertices therefore violate at least
# one of the 432 residue facets. Relabel the 17 strict vertices of turn 6.
reps=[
(0,0,1,1,0,1,0,2,0, 0,0,1,1,0,1,1,1,0, 0,1,1,1,0,0,1,1,0, 0,1,1,1,0,1,0,1,0),
(0,0,2,2,0,0,0,2,0, 0,1,1,1,0,1,1,1,0, 0,1,1,1,0,1,1,1,0, 0,1,1,1,0,1,1,1,0),
(0,1,2,2,0,1,1,2,0)*4]
ix=np.arange(36).reshape(4,3,3)
relabel=[]
for a in product(pp,repeat=4):
    t=np.stack([ix[e][np.ix_(a[e],a[(e+1)%4])] for e in range(4)])
    for rev in (False,True):
        z=t[::-1].transpose(0,2,1) if rev else t
        for h in range(4): relabel.append(np.roll(z,h,axis=0).ravel())
relabel=np.array(relabel)
seen=set()
for p in reps:
    O=set(tuple(x) for x in np.array(p)[relabel].tolist())
    assert not (O & seen)
    seen.update(O)
    print("Nonjoint unrestricted vertex orbit: probability denominator",sum(p[:9]),
          "size",len(O),"violated residue facets per vertex",
          {5:12,6:4,9:1}[sum(p[:9])]*len(families[2])//len(O),flush=True)
print("All unrestricted vertices including the 81 deterministic atoms:",81+len(seen))
```
