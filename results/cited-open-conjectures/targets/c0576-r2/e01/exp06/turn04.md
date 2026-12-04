```python
from itertools import combinations
from collections import Counter, defaultdict
from fractions import Fraction as F
import numpy as np
from scipy.optimize import linprog

def B2(x): return x*(x-1)//2
def B3(x): return x*(x-1)*(x-2)//6

def run(n, C):
    k=(n-2)//2
    edges=lambda i,j: int((i-j)%n in (1,n-1))
    planes=[]
    kind=[]
    sig=defaultdict(lambda:[0]*4)
    dirk=defaultdict(set)
    for i,j,h in combinations(range(n),3):
        l=i^j^h
        if l<=h: continue
        H=(i,j,h,l)
        z=sum(edges(*L) for L in combinations(H,2))
        planes.append(H); kind.append(z)
        dirk[tuple(sorted((i^j,i^h,i^l)))].add(z)
        for L in combinations(H,2): sig[L][z]+=1
    # Each edge-count type contains a whole parallel partition. Thus the
    # uniform empty-flag test is necessary here without vertex transitivity.
    assert {next(iter(S)) for S in dirk.values() if len(S)==1}==set(range(4))
    split=sum(len(S)>1 for S in dirk.values())
    P=np.bincount(kind,minlength=4)
    rows=Counter((edges(*L),tuple(s)) for L,s in sig.items())
    assert all(sum(s)==k for e,s in rows)
    S=np.array([s for e,s in rows]); E=np.array([e for e,s in rows])
    edgeinc=np.array([sum(m*s[j] for (e,s),m in rows.items() if e) for j in range(4)])
    # Only use actual affine cycle symmetries to identify point flags.
    HH=set(planes)
    for g in (lambda x:(x+n//4)%n,lambda x:n-1-x):
        assert all(tuple(sorted(map(g,H))) in HH for H in planes)
        assert all(edges(g(i),g((i+1)%n)) for i in range(n))
    orbits={min((s+t*n//4)%n for s in (i,n-1-i) for t in range(4)) for i in range(n)}
    points=[]
    for i in sorted(orbits):
        others=[j for j in range(n) if j!=i]
        hi=[h for h,H in enumerate(planes) if i in H]
        M=np.array([[int(j in planes[h]) for j in others] for h in hi],dtype=np.int64)
        points.append((M,np.array(kind)[hi],np.array([edges(i,j) for j in others])))

    def point_certs(a,c,p):
        # LP only proposes witnesses. Check every triple and sum over Q.
        for M,T,adj in points:
            rhs=np.array(p)[T]
            sol=linprog(np.ones(n-1),A_ub=-M,b_ub=-rhs,
                        bounds=[(int(v*c),None) for v in adj],method='highs')
            if not sol.success: return False
            w=[F(float(x)).limit_denominator(10**6) for x in sol.x]
            if sum(w)>a or any(x<v*c for x,v in zip(w,adj)): return False
            if any(sum(w[j] for j in np.flatnonzero(row))<b for row,b in zip(M,rhs)):
                return False
        return True

    print("n, plane multiplicities, direction spaces split across edge counts, point orbits:",
          n,P.tolist(),split,len(points),flush=True)
    total=0; potential=0; best={}
    for c in range(1,C+1):
        top=(n-1)*c-1
        cap=4*top//n
        # The cycle induced on a plane is bipartite of degree <=2.
        # The bottom-to-plane and point-to-plane thresholds together are:
        floor=np.array([0,c,2*c,2*c])
        rad=cap-floor+1
        for start in range(0,int(np.prod(rad)),4096):
            ix=np.arange(start,min(start+4096,int(np.prod(rad))),dtype=np.int64)
            p=np.empty((len(ix),4),dtype=np.int64)
            for j in range(4):
                p[:,j]=floor[j]+ix%rad[j]; ix=ix//rad[j]
            lo=np.maximum(n*c//2,(n//4)*p.max(axis=1))
            lo=np.maximum(lo,(p@S.T-(k-1)*c*E).max(axis=1))
            keep=lo<=top
            if not keep.any(): continue
            p,lo=p[keep],lo[keep]
            inc=p@edgeinc
            cv=(p**3)@P+2*n*(k-1)*c**3-3*c*c*inc
            cq=B3(p)@P+(n*(2*k-3)-inc)*B2(c)+2*n*(k-1)*B3(c)
            def vol(a): return a**3-3*n*c*c*a-cv
            # Both V and Q strictly increase for a>=nc/2 here.
            assert B2(n*c//2-1)>n*B2(c)
            left,right=lo.copy(),np.full_like(lo,top+1)
            bad=vol(lo)<=0
            if bad.any():
                while (bad & (left<right)).any():
                    mid=(left+right)//2
                    left=np.where(bad & (vol(mid)<=0),mid+1,left)
                    right=np.where(bad & (vol(mid)>0),mid,right)
                    bad &= left<right
                lo=left
            keep=lo<=top
            if not keep.any(): continue
            q=B3(lo-1)-n*B2(c)*lo-cq
            total+=int((top+1-lo[keep]).sum())
            potential+=int((keep & (q<0)).sum())
            ids=np.flatnonzero(keep)
            i=ids[q[ids].argmin()]
            rec=(int(q[i]),int(lo[i]),tuple(map(int,p[i])),int(vol(lo)[i]))
            if c not in best or rec<best[c]: best[c]=rec
    print("relaxed big tuples including a; plane tuples potentially giving negative Q:",total,potential)
    for c in sorted({1,2,3,4,8,C} & best.keys()):
        q,a,p,v=best[c]
        print("c, lower bound on Q, a, p, V, exact point witnesses at minimizer:",
              c,q,a,p,v,point_certs(a,c,p),flush=True)
    print("least relaxed Q over all c>=2 tested:",min((v[0],c) for c,v in best.items() if c>=2),flush=True)

for n in (16,32,64):
    run(n,12)
```
