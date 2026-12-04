```python
from fractions import Fraction as F
from itertools import combinations, product
from functools import lru_cache
import numpy as np
from scipy.optimize import linprog, milp, Bounds, LinearConstraint
from scipy.sparse import csr_matrix
from scipy.special import roots_legendre

# Periodic core design: give EVERY anchor (k,l) of the 1/N slope lattice
# the same translated quotient polygon P/N, not necessarily a rectangle
# or connected. In units 1/N its translates at x form the rectangular
# lattice with periods 1+x and 1-x. Solve the integral shape-selection
# and edge-repair problem on ONE fundamental rectangle. A strict limiting
# cover would give finite covers by adding O(N) fringe axes at cost O(1/N),
# since we use cores only on |x| <= h < 1.
def trial(M,R,h):
    # P consists of selected 1/M pixels in [-R,R]^2. Impose transpose
    # and simultaneous negation, but NOT independent sign symmetry:
    # in particular the two opposite triangular seam pieces are compatible.
    v=range(-R*M,R*M)
    def orbit(i,j):
        return {(i,j),(j,i),(-1-i,-1-j),(-1-j,-1-i)}
    keys=sorted({min(orbit(i,j)) for i,j in product(v,repeat=2)})
    key={p:t for t,p in enumerate(keys)}
    index={(i,j):key[min(orbit(i,j))] for i,j in product(v,repeat=2)}
    costs=[F(len(orbit(*p)),M*M) for p in keys]
    cores=len(costs)
    # All boundaries have form c+q*p, p=1+sign*x. Include the two
    # boundaries of the fundamental interval. Remove only lines that
    # cannot meet the closed interval anywhere on the entire slab.
    def lines(sign):
        pmin=min(1,1+sign*h)
        Q=int(R//pmin)+3
        ll={(F(i,M),q) for i in range(-R*M,R*M+1) for q in range(-Q,Q+1)}
        return sorted((c,q) for c,q in ll
                      if max(c+q,c+q*(1+sign*h))>=0
                      and min(c+q-1,c+(q-1)*(1+sign*h))<=0)
    sl,wl=lines(1),lines(-1)
    events={F(0),h}
    for sign,ll in [(1,sl),(-1,wl)]:
        for (c,q),(d,r) in combinations(ll,2):
            if q!=r:
                x=sign*((d-c)/(q-r)-1)
                if 0<x<h: events.add(x)
    ev=sorted(events)
    rows=[]
    for lo,hi in zip(ev,ev[1:]):
        x=(lo+hi)/2
        def strips(ll,p):
            yy=sorted({c+q*p for c,q in ll if 0<=c+q*p<=p})
            assert yy[0]==0 and yy[-1]==p
            out=[]
            for a,b in zip(yy,yy[1:]):
                y=(a+b)/2
                # Compute precisely which template pixel coordinates
                # contain some lattice translate of this representative.
                pix=tuple((M*(y-i*p))//1 for i in range(
                    ((y-R)/p).__ceil__(),((y+R)/p).__floor__()+1))
                z=len(costs)
                costs.append(2*(hi-lo)*(b-a))
                out.append((z,pix))
            return out
        ss,ww=strips(sl,1+x),strips(wl,1-x)
        for (i,u),(j,vv) in product(ss,ww):
            rows.append((i,j,*sorted({index[z] for z in product(u,vv)})))
    idx=np.fromiter((i for row in rows for i in row),dtype=np.int32)
    ptr=np.cumsum([0]+list(map(len,rows)),dtype=np.int32)
    A=csr_matrix((np.ones(len(idx)),idx,ptr),shape=(len(rows),len(costs)))
    print("M,R,h",M,R,h,"core orbits",cores,"slabs",len(ev)-1,
          "matrix",A.shape,"nnz",A.nnz,flush=True)
    gh,wt=roots_legendre(32)
    K,L=np.meshgrid(gh/2,gh/2)
    for a in [None,1.,.75,.4,.15]:
        # a=4|S|²=4|W|², diagonal metric with cross-edge diameter 1.
        edge=1 if a is None else 1/np.sqrt(a)
        core=1 if a is None else (wt@((1-a/2+a*(K*K+L*L))**-.5)@wt)/4
        c=np.array(costs,float)*np.r_[np.full(cores,core),np.full(len(costs)-cores,edge)]
        tail=float((1-h)**2)*edge
        lp=linprog(c,A_ub=-A,b_ub=-np.ones(len(rows)),bounds=(0,1),method="highs")
        assert lp.success,lp.message
        print("  a",a,"LP+tail",round(lp.fun+tail,9),end="",flush=True)
        if lp.fun+tail<1-1e-8:
            # At integral core selection each slab's edge repair is
            # bipartite vertex cover, so only core variables need branching.
            opt=milp(c,integrality=np.r_[np.ones(cores),np.zeros(len(c)-cores)],
                     bounds=Bounds(0,1),constraints=LinearConstraint(A,1,np.inf),
                     options={"time_limit":12,"mip_rel_gap":1e-9})
            print("  integer+tail",None if opt.fun is None else round(opt.fun+tail,9),
                  "bound+tail",None if opt.mip_dual_bound is None else
                  round(opt.mip_dual_bound+tail,9),flush=True)
            if opt.fun is not None and opt.fun+tail<1-1e-8:
                print("  P orbit reps",[p for p,t in key.items() if opt.x[t]>.5],
                      flush=True)
        else:
            print(flush=True)
            if a is None: break

for M,R,h in [(2,1,F(7,8)),(4,1,F(7,8)),(6,1,F(3,4)),
              (2,2,F(7,8)),(3,2,F(3,4)),(2,3,F(3,4))]:
    trial(M,R,h)
```
