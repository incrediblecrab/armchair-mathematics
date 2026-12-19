```python
from itertools import combinations, permutations, product
from collections import Counter
import numpy as np

# AG(3,2), gap exactly two. Allow line weights OUTSIDE the path plane,
# including several simultaneously. T is a heaviest plane (ties allowed).
P = range(8)
T = frozenset(range(4))
U = frozenset(range(4,8))
lines = list(map(frozenset, combinations(P,2)))
planes = [frozenset(p for p in P if (p & n).bit_count()%2 == d)
          for n in range(1,8) for d in range(2)]
inside = [l for l in lines if l<=T]
outside = [l for l in lines if not l<=T]
H = [G for l in inside for G in planes if G & T == l] + [U]
adj = np.array([[j for j,G in enumerate(H) if l<=G] for l in outside])
assert adj.shape==(22,3)
op = [(i,j) for i,j in combinations(range(6),2) if not inside[i]&inside[j]]
star = [[i for i,l in enumerate(inside) if p in l] for p in sorted(T)]
per = [[inside.index(frozenset(pi[x] for x in l)) for l in inside]
       for pi in permutations(range(4))]
def C2(n): return n*(n-1)//2
def C3(n): return n*(n-1)*(n-2)//6

# [L,E] for L in T bounds the sum of the two residuals by 2.
# [empty,E] bounds the weight of the parallel plane by 2.
opts = [(u,v) for u in range(3) for v in range(3-u)]
E = np.array([sum(t,())+(z,) for t in product(opts,repeat=6) for z in range(3)],
             dtype=np.int16)
# In a plane G, any two distinct line weights sum to <= b_G:
# use [their intersection,G] when they meet and [empty,G] otherwise.
# Thus every outside line is bounded by the residual in each plane
# through it (and by the actual weight for the parallel plane).
upper0 = np.minimum.reduce([E[:,adj[:,j]] for j in range(3)])
sumE = E[:,adj[:,0]]+E[:,adj[:,1]]+E[:,adj[:,2]]
sumE3 = C3(E).sum(1)
cubeE = (E**3).sum(1)
groups2 = C2(E[:,:12]).reshape(-1,6,2).sum(2)
groupsq = (E[:,:12]**2).reshape(-1,6,2).sum(2)
for h in (2,3,4,5):
    a=h+2
    st=Counter()
    examples=[]
    for c in product(range(h+1),repeat=6):
        if any(tuple(c[i] for i in pi)<c for pi in per): continue
        if any(sum(c[i] for i in s)>h for s in star): continue
        if any(c[i]+c[j]>h for i,j in op): continue
        st['central']+=1
        cc=np.array(c,dtype=np.int16)
        base=np.r_[np.repeat(cc,2),np.int16(0)]
        ids=np.flatnonzero((E<=h-base).all(1))
        st['plane_profiles']+=len(ids)
        # [l,E] also forces 2*c_l >= B_l-a on every outside line.
        B=sumE[ids]+base[adj].sum(1,dtype=np.int16)
        lo=np.maximum(0,(B-a+1)//2)
        up=upper0[ids]
        keep=(lo<=up).all(1)
        ids,B,lo,up=ids[keep],B[keep],lo[keep],up[keep]
        q0=C2(h)-sum(C2(x) for x in c)-groups2[ids]@cc-sumE3[ids]
        v0=a**3-h**3-6*sum(x*x for x in c)-3*(groupsq[ids]@cc)-cubeE[ids]
        # Independently minimize Q and maximize V per outside line.
        # Min/max are only exclusion bounds, not claimed attained together.
        dq=B-a-3  # only weight 2 makes a nonzero Q contribution
        qmin=q0+np.where(lo==2,dq,np.where(up==2,np.minimum(0,dq),0)).sum(1)
        keep=qmin<0
        ids,B,lo,up,v0,qmin=ids[keep],B[keep],lo[keep],up[keep],v0[keep],qmin[keep]
        st['Qmin_negative']+=len(ids)
        vmax=v0+np.maximum.reduce([np.where((lo<=x)&(x<=up),
                                      3*(B-a)*x*x-4*x**3,-10000)
                                    for x in (0,1,2)]).sum(1)
        keep=np.flatnonzero(vmax>0)
        st['unexcluded_plane_profiles']+=len(keep)
        for k in keep:
            st['outside_assignments_to_resolve']+=int(np.prod(up[k]-lo[k]+1,dtype=np.int64))
        for k in keep[:max(0,3-len(examples))]:
            examples.append((c,tuple(map(int,E[ids[k]])),int(qmin[k]),int(vmax[k])))
    print("h,a",h,a,dict(st),"examples (central c, oriented residuals, Qmin,Vmax)",
          examples,flush=True)
```
