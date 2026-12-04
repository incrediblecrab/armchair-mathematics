```python
import itertools as it
import math
from fractions import Fraction as Q
import numpy as np
from scipy.optimize import linprog

# Isolate a one-fold gain on exactly the same rational translation cells.
# Regular tetrahedron: barycentric coordinates lambda, physical metric
# |dlambda|^2/2. Diameter 1. Write J=1/sqrt(2), so half-area = J/4.
# Use the matching-tight motif of turn 6. Translate all seven centers by
# ONE uniform offset in a parallelepiped of side h in three unit edge
# directions. Its volume is J*h^3; its projection on each generator
# plane has area J*h^2, so the natural mass of the offset law is J*h^2.

E=np.eye(4,dtype=int)
F=np.array([(0,0,0),(1,0,0),(1,1,0),(2,1,0),
            (2,1,1),(0,1,1),(0,0,1)],dtype=int)
U=F*np.array([1,2,1])
pairs=list(it.combinations(range(7),2))
def canon(d):
    d=np.array(d,dtype=int)
    g=math.gcd(*map(int,d))
    return tuple(map(int,d//(g if next(x for x in d if x)>0 else -g)))
edges=sorted({canon(E[i]-E[j]) for i,j in it.combinations(range(4),2)})
five=[canon(d) for d in [(-1,1,0,0),(0,0,-1,1),(-5,1,1,3),
                         (0,-1,1,0),(0,-1,0,1)]]
extra=sorted({canon(d) for d in it.permutations((-5,1,1,3))})
target=[set(range(7)),{0,1,2,5,6},{2,5}]

# Exact distance between two projected centers, measured by how large
# the *unprojected* unit-coordinate cube can be before their projected
# interiors meet. It's min_t ||u-t*d||_infty, by intersection of three
# scalar intervals. Ignore zero distances: those projections are merged.
def quotient_gap(u,d):
    return max(Q(abs(int(d[i]*u[j]-d[j]*u[i])),int(abs(d[i])+abs(d[j])))
               for i,j in it.combinations(range(3),2) if d[i] or d[j])

def fit(p,ds):
    A,B,C,D=p
    H=np.array([E[B]-E[A], E[A]-E[C], E[B]-E[D]])
    if not {canon(v) for v in H}<=set(ds):return
    T=U@H
    assert abs(round(np.linalg.det(H[:,1:])))==1
    gaps=[];counts=[];chords=[]
    for d in ds:
        g=np.rint(np.linalg.solve(H[:,1:].T,d[1:])).astype(int)
        assert tuple(g@H)==d
        L2=Q(sum(x*x for x in d),2)
        # Chord of the offset cell has physical length at most
        # h*sqrt(L2)/max|g_i|. This check is valid everywhere, not just
        # at sampled lines or cell centers.
        chords.append(L2/int(max(abs(g)))**2)
        if chords[-1]>1:return
        G=[quotient_gap(U[j]-U[i],g) for i,j in pairs]
        nonzero=[z for z in G if z]
        gaps.append(min(nonzero))
        keys=[tuple(np.cross(g,v)) for v in U]
        assert max(keys.count(v) for v in keys)<=2
        counts.append(len(set(keys)))
    sep=min(gaps)
    # Variables (lambda0,lambda1,lambda2,lambda3,k,h).
    # All seven center translates lambda+k*T_i + [-h/2,h/2]^3 H
    # must stay inside the tetrahedron. Also enforce equality (charge 4)
    # in all three actual sharp opposite-edge covers, a.e. in the cell.
    rows=[];rhs=[]
    def add(row,b):
        rows.append(tuple(map(Q,row)));rhs.append(Q(b))
    for j in range(4):
        add([*map(int,-E[j]),-int(min(T[:,j])),Q(int(abs(H[:,j]).sum()),2)],0)
    for r,j in enumerate((B,C,D)):
        f=E[A]+E[j]
        deriv=T@f
        radius=Q(int(abs(H@f).sum()),2)
        low=sorted(target[r]); high=sorted(set(range(7))-target[r])
        add([*map(int,-f),-int(min(deriv[low])),radius],-Q(1,2))
        if high:add([*map(int,f),int(max(deriv[high])),radius],Q(1,2))
    add([0,0,0,0,-sep,1],0)
    sol=linprog([0,0,0,0,0,-1],A_ub=np.array(rows,float),b_ub=np.array(rhs,float),
                A_eq=[[1,1,1,1,0,0]],b_eq=[1],bounds=(0,None),method="highs")
    if not sol.success or sol.x[-1]<1e-10:return
    v=tuple(Q(float(x)).limit_denominator(10**6) for x in sol.x)
    assert min(v)>=0 and sum(v[:4])==1
    assert all(sum(a*x for a,x in zip(row,v))<=b for row,b in zip(rows,rhs))
    # Verify the claimed three charges directly, with duplicated
    # projected points counted once on each side.
    for r,(j,l,m) in enumerate([(B,C,D),(C,B,D),(D,B,C)]):
        def lines(indices,d):
            return {tuple(np.cross(d[1:],T[i,1:])) for i in indices}
        cost=len(lines(target[r],E[j]-E[A]))+len(
            lines(set(range(7))-target[r],E[l]-E[m]))
        assert cost==4
    return (v[-1],p,v,sep,counts,chords)

for name,ds in [("specified five-axis menu",five),
                ("all six edges plus one tilt",edges+[canon((-5,1,1,3))])]:
    ans=[z for p in it.permutations(range(4)) if (z:=fit(p,ds)) is not None]
    assert ans
    h,p,v,sep,counts,chords=max(ans,key=lambda s:s[0])
    print(name)
    print("  frame permutation; lambda, k, h:",p,v)
    print("  min nonzero projected gap in units k:",sep)
    print("  distinct projected centers by axis:",counts)
    print("  exact squared maximum chord lengths in units h^2:",chords)
    # An arbitrary dominated singleton measure on this union has cell
    # masses m_i (partition boundary ties arbitrarily). Each consecutive
    # pair shares an entire projected cell, hence m_i+m_{i+1}<=J*h^2.
    # Summing the seven inequalities gives 7/2. This is attained: put
    # half the offset law in every cell. Each projected line sees at
    # most two coincident copies, and the per-copy load is <=1.
    #
    # For the common-offset motif, one copy is charged on each DISTINCT
    # projected cell, so its projected counting measures are dominated.
    # Every realization needs four lines, even for an unrestricted menu
    # (no three collinear); four generator lines suffice by pairing
    # consecutive points. Its reward is exactly 4*J*h^2.
    print("  attainable singleton optimum / half benchmark:",14*h*h)
    print("  attainable one-fold reward / half benchmark:",16*h*h)
    print("  exact local improvement factor:",Q(16,14))
    # How many of the 12 tilted orbit directions can be imposed at once
    # without shrinking the DENSITY of this cube law? Refit h afterwards
    # since adding axes can decrease the inter-projection separation.
    A,B,C,D=p
    H=np.array([E[B]-E[A],E[A]-E[C],E[B]-E[D]])
    ok=[]
    for d in extra:
        g=np.rint(np.linalg.solve(H[:,1:].T,d[1:])).astype(int)
        assert tuple(g@H)==d
        if sum(x*x for x in d)<=2*int(max(abs(g)))**2:ok.append(d)
    zz=fit(p,edges+ok)
    assert zz
    print("  simultaneous admissible tilted axes:",len(ok),"of",len(extra),
          "; refitted h:",zz[0],"; local reward / benchmark:",16*zz[0]**2)
```
