```python
from fractions import Fraction as F
from itertools import combinations, product
from math import isqrt, floor
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix

# For ALL selections from a menu at once. The endpoint trapezoid is a
# lower bound on the integral of each selection's concave slab cut value.
# At endpoint z, pack weights in atom cells, saturating the shorter side
# and respecting capacities on the other side. Removing selected tiles
# deletes at most their packed weights from this bipartite cut dual.
def test(n, slopes, halo=0):
    k=F(n,2)
    sites=range(-halo,n+halo)
    tiles=list(product(sites,sites,slopes,slopes))
    lines={(F(i)-k,F(p)) for i in range(-halo,n+halo+1) for p in slopes}
    ev={-k,F(0),k}
    for eps in [-1,1]:
        fam=lines|{(-k,-eps),(k,eps)}
        for (u,p),(v,q) in combinations(fam,2):
            if p!=q:
                z=F(v-u,p-q)
                if -k<z<k: ev.add(z)
    ev=sorted(ev)
    cells=0
    ur=[]; uc=[]; uv=[]; ub=[]
    er=[]; ec=[]; eb=[]
    blocks=[]
    for j in range(1,len(ev)-1):
        z=ev[j]; wt=(ev[j+1]-ev[j-1])/2
        def atoms(half):
            v=sorted({-half,half}|{a+p*z for a,p in lines if -half<a+p*z<half})
            ix={val:i for i,val in enumerate(v)}
            def idx(i,p): return ix[min(half,max(-half,F(i)-k+p*z))]
            span={(i,p):range(idx(i,p),idx(i+1,p)) for i in sites for p in slopes}
            return [(b-a)*wt for a,b in zip(v,v[1:])],span
        A,I=atoms(k+z); B,J=atoms(k-z)
        m,r=len(A),len(B)
        start=cells
        cells+=m*r
        def constraints(caps,groups,eq):
            for cap,group in zip(caps,groups):
                if eq:
                    row=len(eb); eb.append(float(cap))
                    er.extend([row]*len(group)); ec.extend(group)
                else:
                    row=len(ub); ub.append(float(cap))
                    ur.extend([row]*len(group)); uc.extend(group); uv.extend([1]*len(group))
        constraints(A,[list(range(start+i*r,start+(i+1)*r)) for i in range(m)],z<=0)
        constraints(B,[list(range(start+l,cells,r)) for l in range(r)],z>0)
        blocks.append((z,start,A,B,I,J))
    first=len(ub)
    ub.extend([0.]*len(tiles))
    for h,(i,j,p,q) in enumerate(tiles):
        for z,start,A,B,I,J in blocks:
            ids=[start+a*len(B)+b for a in I[i,p] for b in J[j,q]]
            ur.extend([first+h]*len(ids)); uc.extend(ids); uv.extend([1]*len(ids))
        ur.append(first+h); uc.append(cells); uv.append(-1/float(2+p*p+q*q)**0.5)
    def mat(R,C,V,H):
        return coo_matrix((V,(R,C)),shape=(H,cells+1)).tocsr()
    res=linprog(np.r_[np.zeros(cells),1.], A_ub=mat(ur,uc,uv,len(ub)), b_ub=ub,
                A_eq=mat(er,ec,np.ones(len(er)),len(eb)), b_eq=eb, bounds=(0,None),
                method="highs",options={"time_limit":35.0})
    tag=f"n={n} velocities={len(slopes)**2} halo={halo} N={len(tiles)} slabs={len(ev)-1} variables={cells}"
    if not res.success:
        print(tag,res.message,flush=True);return
    # The floats merely suggest a packing. Reconstruct in rationals and
    # explicitly check every marginal, the full baseline and every price.
    loads=[F(0)]*len(tiles); mass=F(0)
    den=10**10
    for z,start,A,B,I,J in blocks:
        m,r=len(A),len(B)
        ar=A.copy(); br=B.copy(); D=[[F(0)]*r for _ in A]
        for i,j in product(range(m),range(r)):
            d=min(ar[i],br[j],F(max(0,floor(res.x[start+i*r+j]*den)),den))
            D[i][j]=d; ar[i]-=d; br[j]-=d
        for i,j in product(range(m),range(r)):
            d=min(ar[i],br[j]); D[i][j]+=d; ar[i]-=d; br[j]-=d
        assert all(sum(D[i])<=A[i] for i in range(m))
        assert all(sum(D[i][j] for i in range(m))<=B[j] for j in range(r))
        local=sum(map(sum,D)); assert local==min(sum(A),sum(B))
        mass+=local
        for h,(i,j,p,q) in enumerate(tiles):
            loads[h]+=sum(D[a][b] for a in I[i,p] for b in J[j,q])
    assert mass==F(n*n,2)
    sq=max(w*w*(2+p*p+q*q) for w,(_,_,p,q) in zip(loads,tiles))
    den=10**7
    a=isqrt((sq*den**2).numerator//(sq*den**2).denominator)
    a+=int(F(a*a,den**2)<sq)
    assert sq<=F(a*a,den**2)
    print(tag,"exact saving/cost upper <=",F(a,den),"LP factor",round(res.fun,9),flush=True)

for n in (2,4,6):
    test(n,(-1,1,2,-2))
for n,h in [(2,1),(4,1),(6,0)]:
    test(n,(-2,-1,0,1,2),h)
```
