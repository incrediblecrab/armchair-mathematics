```python
from itertools import combinations, permutations
from math import isqrt
import numpy as np
import sympy as s
from scipy.optimize import linprog

Q = s.Rational
e = Q(1,12)

# The prompt does not give the four extension lengths. Specify them as
# (left H,right H,left D,right D), in units of e, and vary their ordering.
def instance(n, ext):
    n = Q(n)
    k,b,r = (n*n-3)/(4*n),(n*n+1)/(4*n),(n*n+3)/2
    T = 5*(n*n+1)/(n*n+9)
    I = [(-1-e*ext[0],3+e*ext[1]),(1-e*ext[2],5+e*ext[3])]
    w = [b,-5*b]
    # Check the planted path before testing any dictionary.
    X = [(-1,0),(1,1),(3,0),(5,1)]
    p = [5*(n*n+6),15,15,n*n-6]
    p = [a/(6*(n*n+9)) for a in p]
    J = [p[0]/2,(p[0]-p[1])/2,5*p[3]/2]
    xy = [(u,k*u+w[t]) for u,t in X]
    assert min(p+J)>0 and sum(p)==1
    for i,(u,v) in enumerate(xy):
        for d,y in enumerate((u,r*v)):
            assert sum(J[min(i,j)]*(xy[i][d]-xy[j][d]) for j in range(4) if abs(j-i)==1)==p[i]*y
    assert all(sum(a*x[d]**2 for a,x in zip(p,xy))==T for d in (0,1))
    grids = []
    for t,(l,h) in enumerate(I):
        # c(u) = cross-rail conductance per unit mass, by normal balance.
        a = (r-1)*k/(w[t]-w[1-t])
        c = r*w[t]/(w[t]-w[1-t])
        G = {l,h,Q(0),-w[t]/k,-c/a}
        for z in I[1-t]:
            # Opposite-vertex leaf polynomial: (u-z)(a*u+c)-u.
            m,q = c-a*z-1,-c*z
            disc = m*m-4*a*q
            if disc>=0:
                G.update([(-m+s.sqrt(disc))/(2*a),(-m-s.sqrt(disc))/(2*a)])
        grids.append(sorted((u for u in G if l<=u<=h), key=float))
    return k,b,r,T,grids

def contact_lp(inst, rational_only, certify=False):
    k,b,r,T,grids = inst
    sites = [(u,k*u+w,t) for t,(G,w) in enumerate(zip(grids,[b,-5*b]))
             for u in G if not rational_only or u.is_Rational]
    N=len(sites)
    pairs=list(combinations(range(N),2))
    M=s.zeros(2*N+3,N+len(pairs))
    rhs=s.zeros(M.rows,1)
    rhs[2*N:,0]=s.Matrix([Q(5,6),Q(1,6),T])
    for i,(u,v,t) in enumerate(sites):
        M[2*i,i],M[2*i+1,i]=-u,-r*v
        M[2*N+t,i],M[-1,i]=1,u*u
    for c,(i,j) in enumerate(pairs,N):
        for d in (0,1):
            delta=sites[i][d]-sites[j][d]
            M[2*i+d,c],M[2*j+d,c]=delta,-delta
    cost=np.r_[np.zeros(N),np.ones(len(pairs))]
    out=linprog(cost,A_eq=np.array(M,dtype=float),b_eq=np.array(rhs,dtype=float).ravel(),
                bounds=(0,None),method="highs")
    if not out.success:
        assert out.status==2,out.message
        return False,None
    if not certify:
        return True,None
    cols=list(map(int,np.flatnonzero(out.x>1e-8)))
    V=M[:,cols]
    rows=list(V.T.rref()[1])
    assert len(rows)==len(cols)
    y=V[rows,:].inv()*rhs[rows,:]
    assert min(y)>0 and V*y==rhs
    z=dict(zip(cols,y))
    assert sum(z.get(i,0)*v*v for i,(u,v,t) in enumerate(sites))==T
    return True, ([(i,"HD"[t],u,z[i]) for i,(u,v,t) in enumerate(sites) if i in z],
                  [(i,j,z[c]) for c,(i,j) in enumerate(pairs,N) if c in z])

base=(1,2,3,4)
for n in (3,Q(13,4),Q(7,2),4,5,6,8,12,24):
    inst=instance(n,base)
    ok,cert=contact_lp(inst,True,True)
    if n==3:
        print("n=3 rail dictionary abscissae:",inst[-1])
        print("rational witness (indices, rail, u, mass; edges):",cert)
    if ok:
        print("exact equality",n,inst[3], "positive masses/edges",*[len(a) for a in cert])
    else:
        print("n",n,"rational subset failed; full contact system feasible?",contact_lp(inst,False)[0])

for n in (3,4,6,12):
    counts=[0,0,0]
    for h in permutations(base):
        inst=instance(n,h)
        if contact_lp(inst,True,True)[0]: counts[0]+=1
        elif contact_lp(inst,False)[0]: counts[1]+=1
        else:
            counts[2]+=1
            print("Farkas candidate n,extension:",n,h,flush=True)
    print("permutations at n",n,"exact rational / requires radicals / candidate infeasible:",counts,flush=True)
```
