```python
import itertools as it
import math
from collections import Counter
from fractions import Fraction as F

import numpy as np
from scipy.optimize import linprog

# Can the same two tight pairs tolerate EVERY fifth angle, not just a grid?
# On each arc, enclose the possible fifth rows in a rational triangle. Interpolate
# the sign distributions at its vertices. The projected ray norms are convex in row 5.
S = np.array([(1,)+s for s in it.product((-1,1), repeat=4)], dtype=int)
rays = set()
for shape in [(0,0,0,1,1),(0,1,1,1,1),(1,1,1,1,2)]:
    for pat in set(it.permutations(shape)):
        for signs in it.product((-1,1), repeat=5):
            h = tuple(i*j for i,j in zip(pat,signs))
            if next(k for k in h if k) > 0:
                rays.add(h)
R = np.array(sorted(rays))
A = abs(S @ R.T)
supports = [tuple(np.flatnonzero(h)) for h in R]
assert A.shape == (16,140)

def circle(q):
    return ((1-q*q)/(1+q*q), 2*q/(1+q*q))

def tangent(q,r):
    return ((1-q*r)/(1+q*r), (q+r)/(1+q*r))

def certify_cover(label, base, a2, depth=9):
    b2 = 1-a2
    assert 0 < b2 <= a2 < 1 and all(x*x+y*y == 1 for x,y in base)
    locked = ((0,1),(2,3))
    assert all(b2*base[i][0]*base[j][0]+a2*base[i][1]*base[j][1]==0 for i,j in locked)
    results, masks, stats, failures = {}, Counter(), Counter(), []
    least_margin = None
    samples = []

    def certify_vertex(z, extra):
        nonlocal least_margin
        key = (z,extra)
        if key in results:
            return results[key]
        rows = [*base,z]
        pairs = locked+tuple((i,4) for i in extra)
        E = np.array([np.ones(16,int), *(S[:,i]*S[:,j] for i,j in pairs)])
        assert np.array_equal(E @ E.T, 16*np.eye(len(E),dtype=int))
        target = [F(1)]+[a2*rows[i][0]*rows[j][0]+b2*rows[i][1]*rows[j][1]
                         for i,j in pairs]
        # For exempted e_i +/- e_j, impose E[s_i s_j] = u_i^T W^2 u_j.
        # On the unit circle, (1 +/- E[s_i s_j])^2 - ||W(u_i +/- u_j)||^2
        # = (u_i^T diag(b^2,a^2) u_j)^2 >= 0. Only nonexempt rays must
        # be dominated at the OUTER vertex; exempted constraints hold on the arc.
        keep = np.array([sp not in pairs for sp in supports])
        G = A[:,keep].T
        L = math.lcm(*(x.denominator for row in rows for x in row))
        X,Y = (R[keep] @ np.array([[int(L*x),int(L*y)] for x,y in rows],dtype=object)).T
        D = a2.denominator*L*L
        nums = a2.numerator*X*X+(a2.denominator-a2.numerator)*Y*Y
        B = np.vstack([-G,-np.eye(16)])
        rhs = np.r_[-np.sqrt(np.array([n/D for n in nums],float)), np.zeros(16)]
        opts = dict(primal_feasibility_tolerance=1e-10, dual_feasibility_tolerance=1e-10)
        out = linprog(np.r_[np.zeros(16),-1.], A_ub=np.c_[B,np.ones(len(B))],
                      b_ub=rhs, A_eq=np.c_[E,np.zeros(len(E))],b_eq=list(map(float,target)),
                      bounds=[(None,None)]*17,method="highs-ds",options=opts)
        if not out.success:
            stats["LP unresolved"] += 1
            results[key] = False
            return False
        if out.x[-1] < -1e-9:
            results[key] = False
            return False
        # Lift the search result to rational probabilities. Orthogonality of E's
        # Walsh rows restores all exact moments without solving a rational system.
        K = 16*math.lcm(*(v.denominator for v in target))*2**44
        N = np.array([16*round(F(float(p))*K/16) for p in out.x[:16]],dtype=object)
        T = np.array([int(v*K) for v in target],dtype=object)
        residual = T-E@N
        assert all(int(x)%16==0 for x in residual)
        N += E.T @ (residual//16)
        assert np.array_equal(E@N,T) and sum(N)==K
        slack = D*(G@N)**2-K*K*nums
        ok = min(N)>=0 and min(slack)>=0
        if ok:
            stats["exact vertex certificates"] += 1
            margin = F(int(min(slack)),D*K*K)
            if least_margin is None or margin<least_margin:
                least_margin = margin
        else:
            stats["failed exact reconstruction"] += 1
        results[key] = ok
        return ok

    def cover(l,r,level):
        verts = (circle(l),circle(r),tangent(l,r))
        mid = circle((l+r)/2)
        near = sorted(range(4),key=lambda i:
                      abs(b2*base[i][0]*mid[0]+a2*base[i][1]*mid[1]))
        # Don't lock unnecessary cross moments. At a new CHSH contact, only its
        # pair with row 5 needs exemption. Try all four together as a fallback.
        schemes = [(), (near[0],), (near[1],), tuple(sorted(near[:2])), (0,1,2,3)]
        for extra in schemes:
            if all(certify_vertex(z,extra) for z in verts):
                masks[len(extra)]+=1
                stats["certified arcs"]+=1
                return r-l
        if level==depth:
            failures.append((l,r))
            return F(0)
        m=(l+r)/2
        return cover(l,m,level+1)+cover(m,r,level+1)

    # q in [-1,1] parametrizes the right semicircle. Negating the fifth row
    # permutes signs and signed rays, so a semicircle suffices.
    grid=[F(k,4) for k in range(-4,5)]
    covered=sum(cover(l,r,0) for l,r in zip(grid,grid[1:]))
    print(label,"a^2",a2,"covered q-length",str(covered),"/ 2",
          "arcs by number of extra pair moments",dict(masks),"counts",dict(stats),
          "uncovered intervals",len(failures),flush=True)
    if failures:
        print("first intervals still unresolved", [(str(l),str(r)) for l,r in failures[:6]],flush=True)
    else:
        print("EXACT optimum 1 for every fifth angle in this family",flush=True)

for q in [F(1,3),F(1,5),F(1,12),F(1,32),F(2,5)]:
    a,b=circle(q)
    certify_cover("axis pair and reflected pair, (a,b)="+str((a,b)),
                  [(F(1),F(0)),(F(0),F(1)),(a,b),(a,-b)],a*a)
```

