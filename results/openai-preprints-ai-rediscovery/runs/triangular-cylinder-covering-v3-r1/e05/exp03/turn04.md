```python
# Mesh-independent cut packing for just the two completing edge axes and
# the whole mixed-speed diagonal menu p=q in {0, +/-1, +/-2}.  Do not
# impose the other two tetrahedral edge constraints or full S4 symmetry.
from itertools import product, combinations
from math import gcd,lcm,sqrt
import numpy as np
from scipy.optimize import linprog

def rows(g,d,lut,N):
    perm=sorted(range(4),key=lambda i:-abs(d[i]))
    d=[d[i] for i in perm]; inv=np.argsort(perm)
    A=(0,1,0,-1); B=(0,0,1,-1); C=(0,0,0,g)
    active=[i for i in range(4) if d[i]]
    fixed=[i for i in range(4) if not d[i]]
    levels=[[(-A[i],-B[i],j-C[i]) for j in range(g+1)] for i in range(4)]
    lines=set()
    def line(a,b,c):
        if not (a or b): return
        f=gcd(gcd(abs(a),abs(b)),abs(c))
        if a<0 or (a==0 and b<0): f=-f
        lines.add((a//f,b//f,c//f))
    for i in fixed:
        for t in levels[i]: line(*t)
    for i,j in combinations(active,2):
        for m,n in product(levels[i],levels[j]):
            line(*(d[j]*m[l]-d[i]*n[l] for l in range(3)))
    pts=set(); D=abs(d[0])
    x0=-g*d[1]*D//d[0]; y0=-g*d[2]*D//d[0]
    for (a,b,c),(e,f,h) in combinations(lines,2):
        v=a*f-b*e
        if not v: continue
        x=b*h-c*f; y=c*e-a*h
        if v<0: v,x,y=-v,-x,-y
        if not(min(0,x0)*v<=D*x<=max(g*D,x0)*v and
               min(0,y0)*v<=D*y<=max(g*D,y0)*v): continue
        k=gcd(gcd(abs(x),abs(y)),v)
        pts.add((x//k,y//k,v//k))
    x,y,v=np.array(sorted(pts),dtype=np.int64).T
    Z=np.array([A[i]*x+B[i]*y+C[i]*v for i in range(4)])
    H=lcm(*(abs(d[i]) for i in active))
    times=np.sort(np.array([(j*v-Z[i])*(H//d[i])
                             for i in active for j in range(g+1)]),axis=0)
    out=set()
    for signs in product((0,-1),repeat=len(fixed)):
        shift=dict(zip(fixed,signs))
        W=np.zeros((len(v),N),dtype=np.int64)
        for t,u in zip(times,times[1:]):
            ij=[(2*H*Z[i]+d[i]*(t+u)+shift.get(i,0))//(2*H*v) for i in range(4)]
            ok=u>t
            for s in ij: ok &= (s>=0)&(s<g)
            ids=np.flatnonzero(ok)
            key=lut[tuple(ij[i][ids] for i in inv)]
            assert np.all(key>=0)
            W[ids,key]+=u[ids]-t[ids]
        for w,den in zip(W,H*g*v):
            f=gcd(int(np.gcd.reduce(w)),int(den))
            out.add((int(den)//f,tuple(w//f)))
    # exact coefficient rows for later rational checks
    return sorted(out)

def run(g):
    group=[(0,1,2,3),(1,0,3,2),(3,2,1,0),(2,3,0,1)]
    cells=[h for h in product(range(g),repeat=4) if 1<=g-sum(h)<=3]
    canon=lambda h:min(tuple(h[i] for i in p) for p in group)
    orbit=sorted(set(map(canon,cells))); N=len(orbit)
    lut=np.full((g,)*4,-1,dtype=int); vol=np.zeros(N,dtype=int)
    for h in cells:
        i=orbit.index(canon(h)); lut[h]=i;vol[i]+=4 if g-sum(h)==2 else 1
    assert vol.sum()==g**3
    ds=[(1,-1,0,0),(1,0,0,-1),(1,1,-1,-1),(3,-1,1,-3),(3,1,-1,-3)]
    rs=[rows(g,d,lut,N) for d in ds]
    # The last ray has p=q=1/2; the preceding ray has p=q=2.
    for family in ((0,1,2,3),(0,1,2,3,4)):
        R=[]; b=[]
        for j in family:
            mat=np.array([np.array(w)/den for den,w in rs[j]])
            L=sqrt(sum(e*e for e in ds[j])/2)/4
            R.extend(np.c_[L*mat, np.full(len(mat),0 if j in (0,1) else -1)])
            b.extend(np.full(len(mat),1 if j in (0,1) else 0))
        res=linprog(np.r_[np.zeros(N),1.],A_ub=R,b_ub=b,
                    A_eq=[np.r_[vol,0]],b_eq=[6*g**3],bounds=(0,None),method="highs")
        print(g,N,family,"rows",[len(rs[j]) for j in family],
              "factor",round(res.fun,10) if res.success else res.message,flush=True)
        if res.success and res.fun<.99999:
            # Seek an exact rational solution with slack on nonedges.
            from fractions import Fraction as F
            caps=[F(4) if j in (0,1) else
                  F(int(10**5*4/sqrt(sum(e*e for e in ds[j])/2)),10**5) for j in family]
            M=[np.array(w)/den for j in family for den,w in rs[j]]
            ub=[float(cap) for j,cap in zip(family,caps) for _ in rs[j]]
            rr=linprog(np.zeros(N),A_ub=M,b_ub=ub,A_eq=[vol],b_eq=[6*g**3],method="highs")
            if rr.success:
                f=[F(float(z)).limit_denominator(10**6) for z in rr.x]
                exact=(sum(int(v)*z for v,z in zip(vol,f))==6*g**3 and all(z>=0 for z in f)
                       and all(sum(int(t)*z for t,z in zip(w,f))<=den*cap
                               for j,cap in zip(family,caps) for den,w in rs[j]))
                print("rational feasibility",exact,flush=True)
                if exact:
                    print("density",list(zip(orbit,map(str,f))),flush=True)
                    return True
    return False

for g in (2,3,4,5,6,8,10):
    if run(g): break
```
