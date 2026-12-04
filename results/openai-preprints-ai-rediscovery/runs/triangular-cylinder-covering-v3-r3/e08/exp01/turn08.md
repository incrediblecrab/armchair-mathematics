```python
from fractions import Fraction as F
from itertools import product, combinations
import numpy as np
from scipy.sparse import csr_matrix
from scipy.optimize import linprog, milp, Bounds, LinearConstraint

# Integral core selection with exact edge repair. Edge bases are unions of
# trapezoids between projected core boundaries, not quotient grid squares.
# Enforce the s,w reflections and (-x,w,s) symmetry on the trial covers.
def area_core(k,l,u,v):
    # Quotient coordinates (s-kx-k, w+lx-l). T projects to these 4 points.
    p=[(1-2*k,0),(0,1-2*l),(-1-2*k,0),(0,-1-2*l)]
    for j,c,t in [(0,-u,1),(0,u,-1),(1,-v,1),(1,v,-1)]:
        out=[]
        for a,b in zip(p,p[1:]+p[:1]):
            r=t*(a[j]-c); z=t*(b[j]-c)
            if r>=0: out.append(a)
            if r*z<0: out.append(tuple((r*y-z*x)/(r-z) for x,y in zip(a,b)))
        p=out
    return abs(sum(x*v-y*u for (x,y),(u,v) in zip(p,p[1:]+p[:1])))/2

def search(N,ends,rs):
    grid=sorted(set(abs(F(2*i+1-N,2*N)) for i in range(N))) if not ends else [
        F(i,2*N) for i in range(N%2,N+1,2)]
    radii=[F(j,4*N) for j in rs]
    reps={}; rect=[]; caps=[]; vel=[]
    for k,l,u,v in product(grid,grid,radii,radii):
        key=min((k,l,u,v),(l,k,v,u))
        if key not in reps:
            reps[key]=len(caps)
            mult=(1 if k==0 else 2)*(1 if l==0 else 2)*(1 if (k,u)==(l,v) else 2)
            caps.append(mult*area_core(k,l,u,v)); vel.append((k,l))
        rect.append((k,l,u,v,reps[key]))
    nc=len(caps)
    sl={(F(0),F(0)),(F(1,2),F(1,2))}
    wl={(F(0),F(0)),(F(-1,2),F(1,2))}
    for k,l,u,v,j in rect:
        sl.update([(k,k+u),(k,k-u)])
        wl.update([(-l,l+v),(-l,l-v)])
    ev={F(0),F(1)}
    for lines in (sl,wl):
        for (u,p),(v,q) in combinations(lines,2):
            if u!=v:
                z=(p-q)/(v-u)
                if 0<z<1: ev.add(z)
    rows=[]
    ev=sorted(ev)
    for a,b in zip(ev,ev[1:]):
        x=(a+b)/2
        def strips(lines,h,j):
            ys=sorted({k*x+t for k,t in lines if 0<=k*x+t<=h})
            out=[]
            for y,z in zip(ys,ys[1:]):
                i=len(caps); caps.append(4*(b-a)*(z-y)); vel.append(None)
                m=(y+z)/2
                hits={r for r,(k,l,u,v,_) in enumerate(rect) if
                      (abs(m-k*(1+x))<=u if j==0 else abs(m-l*(1-x))<=v)}
                out.append((i,hits))
            return out
        ss=strips(sl,(1+x)/2,0); ww=strips(wl,(1-x)/2,1)
        for (i,p),(j,q) in product(ss,ww):
            rows.append([i,j]+sorted({rect[r][4] for r in p&q}))
    idx=[j for row in rows for j in row]
    A=csr_matrix((np.ones(len(idx)),idx,np.cumsum([0]+[len(r) for r in rows])),
                 shape=(len(rows),len(caps)))
    print("N",N,"endpoints",ends,"radii",rs,"core orbits",nc,
          "slabs",len(ev)-1,"pullback LP",A.shape,flush=True)
    for a in [None,1.,.6]:
        # a=4|S|²=4|W|², diagonal metric with cross edges of length 1.
        # None uses the universal lower price 1; an integral solution
        # there is not necessarily a cheap physical cover.
        c=np.array([float(z)*(1 if a is None else
                     1/np.sqrt(a) if v is None else
                     1/np.sqrt(1-a/2+a*float(v[0]**2+v[1]**2)))
                     for z,v in zip(caps,vel)])
        lp=linprog(c,A_ub=-A,b_ub=-np.ones(len(rows)),bounds=(0,1),method="highs")
        assert lp.success,lp.message
        if lp.fun>=1-1e-8:
            print("  a",a,"LP lower",round(lp.fun,9),flush=True)
            if a is None: break
            continue
        # With integral core variables the remaining matrix is bipartite
        # vertex cover independently on each slab, hence already integral.
        opt=milp(c,integrality=np.r_[np.ones(nc),np.zeros(len(c)-nc)],
                 constraints=LinearConstraint(A,1,np.inf),bounds=Bounds(0,1),
                 options={"time_limit":22,"mip_rel_gap":1e-9})
        print("  a",a,"fractional",round(lp.fun,9),"integer incumbent",
              opt.fun,"bound",opt.mip_dual_bound,flush=True)

for N,ends,rs in [(2,False,[1,2,3,4]),(3,False,[1,2,3,4]),
                  (2,True,[1,2,3,4]),(4,True,[1,2,3,4]),
                  (5,False,[1,2,3]),(6,True,[1,2,3])]:
    search(N,ends,rs)
```
