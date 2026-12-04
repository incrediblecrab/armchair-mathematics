```python
from itertools import combinations, permutations, product
from math import comb, gcd
import numpy as np

seeds = [(1,0,0,0,0),(1,1,0,0,0),(1,0,1,0,0),
         (2,1,0,0,0),(2,0,1,0,0),(3,1,0,0,0),(3,0,1,0,0)]
rev = [0,4,3,2,1]
def layer(mask):
    v = {(0,)*5,(1,)*5}
    for i,w in enumerate(seeds):
        if mask >> i & 1:
            v.update(w[k:]+w[:k] for k in range(5))
    return np.array(sorted(v),dtype=np.int64)

# Complete H-description from all affinely independent facet-sized subsets.
def facets(V):
    U=np.unique(V,axis=0)
    d=U.shape[1]
    T=np.array(list(combinations(range(len(U)),d)))
    v=U[T[:,0]]
    dif=U[T[:,1:]]-v[:,None,:]
    if d==3:
        n=np.cross(dif[:,0],dif[:,1])
    else:
        perms=[(p,(-1)**sum(p[i]>p[j] for i,j in combinations(range(d-1),2)))
               for p in permutations(range(d-1))]
        n=np.empty((len(T),d),dtype=np.int64)
        for j in range(d):
            A=np.delete(dif,j,axis=2)
            n[:,j]=(-1)**j*sum(s*A[:,range(d-1),p].prod(axis=1) for p,s in perms)
    nz=n.any(axis=1)
    n,v=n[nz],v[nz]
    n//=np.gcd.reduce(abs(n),axis=1)[:,None]
    b=(n*v).sum(axis=1)
    gap=n@U.T-b[:,None]
    hi,lo=gap.max(axis=1)==0,gap.min(axis=1)==0
    assert not (hi&lo).any()
    return np.unique(np.vstack([np.c_[n[hi],b[hi]],-np.c_[n[lo],b[lo]]]),axis=0)

B=np.array([v for v in product(range(-4,5),repeat=3) if gcd(*v)==1])
covered=[set() for _ in B]
S={}
for mask in range(1,128):
    V=layer(mask)
    Y=(V+V[:,rev])[:,:3]
    F=facets(Y)
    N=[]
    for m in range(8):
        G=2*np.array(list(product(*(range(m*int(x)//2+1) for x in Y.max(axis=0)))))
        G=G[(G@F[:,:3].T<=m*F[:,3]).all(axis=1)]
        N.append(len(G))
        if m==1:
            sc=B@Y.T
            h=sc.max(axis=1)
            bad=((sc==h[:,None]).sum(axis=1)>=2)&((B@G.T).max(axis=1)<h)
            for k in np.flatnonzero(bad): covered[k].add(mask)
    S[mask]=np.convolve(N,[1,-1,-3,3,3,-3,-1,1])[:8]
    assert S[mask][7]==0  # (1+t)*S has degree <=7 by the half-integral Ehrhart denominator
left=set(range(1,128)); shortlist=[]
while left:
    i=max(range(len(B)),key=lambda j:(len(left&covered[j]),-abs(B[j]).sum()))
    assert left&covered[i]
    shortlist.append((B[i].tolist(),len(left&covered[i])))
    left-=covered[i]
print("D5 obstruction certificate: normals on (2*x0,x1+x4,x2+x3), newly covered masks:",shortlist)
print("All 127 nevertheless have polynomial character series.",flush=True)

# Exact fixed-dilate traces on the sparse D5 generators. For the other
# distance j the coordinate permutation i -> 2i gives the same traces.
# For larger masks ordinary h* monotonicity gives coefficientwise bounds.
gen={0:1,1:2,2:2,3:8,4:8,5:32,6:32}
Hvals=(1,2,3)
D={}
def fibers(F,a,m,H,strict):
    if not m: return int(not strict)
    X=np.array(list(product(range(int(strict),a*m+1-int(strict)),repeat=5)),
               dtype=np.int64).reshape(-1,5)
    X=X[X.sum(axis=1)<=5*m-int(strict)]
    L=np.full(len(X),-H*m+int(strict),dtype=np.int64)
    U=-L.copy(); ok=np.ones(len(X),dtype=bool)
    for row in F:
        q=int(row[5])
        b=H*(m*row[6]-X@row[:5])-int(strict)
        if q>0: U=np.minimum(U,b//q)
        elif q<0: L=np.maximum(L,-(b//(-q)))
        else: ok &= b>=0
    return int(np.maximum(U[ok]-L[ok]+1,0).sum())

den=[(-1)**j*comb(7,j) for j in range(8)]
for mask in sorted(set(gen.values())):
    V=layer(mask)
    F=facets(np.vstack((np.c_[V,np.ones(len(V),dtype=int)],
                        np.c_[V[:,rev],-np.ones(len(V),dtype=int)])))
    for H in Hvals:
        C=[fibers(F,int(V.max()),m,H,False) for m in range(4)]
        T=[fibers(F,int(V.max()),m,H,True) for m in range(4)]
        d=np.r_[np.convolve(C,den)[:4],np.convolve(T,den)[3:0:-1]]
        r=np.r_[np.convolve([1]*5,[1,4*H-1]),0]
        s=S[mask][:7]
        nums=np.array([d+4*r+5*s,d+4*r-5*s,2*(d-r)])
        assert (nums%10==0).all()
        D[mask,H]=d
        if H==1:
            print("singleton mask",mask,"H=1 closed/interior 0..3",C,T,
                  "D,R,S",d.tolist(),r.tolist(),s.tolist(),
                  "sign",(nums[1]//10).tolist(),flush=True)
for H in Hvals:
    r=np.r_[np.convolve([1]*5,[1,4*H-1]),0]
    unresolved=[]; worst=10**9
    for mask in range(1,128):
        d=np.maximum.reduce([D[gen[i],H] for i in range(7) if mask>>i&1])
        s=S[mask][:7]
        bounds=np.array([d+4*r-5*abs(s),2*(d-r)])
        # Degree one is independently effective (Cor. 6.7).
        if (bounds[:,2:]<0).any(): unresolved.append(mask)
        worst=min(worst,int((d+4*r-5*s)[2:5].min()))
    print("H",H,"effectivity certified by singleton lower bounds:",127-len(unresolved),
          "/127; unresolved:",unresolved,"minimum sign numerator lower bound in degrees 2..4:",worst)
```
