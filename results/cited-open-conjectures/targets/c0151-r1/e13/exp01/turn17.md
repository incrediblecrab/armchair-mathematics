```python
import os
for z in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[z] = "1"

from itertools import combinations
from collections import Counter
from math import isqrt
import numpy as np
from scipy.optimize import minimize, linprog
from sympy import Matrix
from sympy.polys.matrices import DomainMatrix

# The only imperfect lower-clique support has false twins 1,2.
# Merge their independent cells and identify the remaining core exactly.
v = [0,1,2,3,5,7,9,11,13,15]
adj = lambda i,j: 3 <= abs(i-j) <= 14
assert not adj(1,2) and all(adj(1,k)==adj(2,k) for k in v if k not in (1,2))
v.remove(2)
n = 9
assert all(adj(v[i],v[j]) == (min(j-i,9-j+i)>=2) for i,j in combinations(range(n),2))
print("merged core = complement C9; residue order",v,flush=True)

# For each exceptional vertex p, give the other eight vertices the
# centered simplex vectors of four colors, in consecutive pairs
# starting at p+1. Give p the mean of the first and fourth vectors.
# Z is their Gram matrix. Work in units of 1/16, checking the precise
# Frobenius slack against 9/16, not just an arbitrary quadratic test.
X = 4*np.eye(4,dtype=int)-np.ones((4,4),dtype=int)
B = np.array([[int(adj(i,j)) for j in v] for i in v])
E = np.eye(n,dtype=np.int64)
V, A = [], []
weights = np.array([1,2,2,2,2,2],dtype=int)
for p in range(n):
    vec = np.roll(np.vstack(((X[0]+X[3])//2,np.repeat(X,2,axis=0))),p,axis=0)
    # vec/4 are the centered vectors. Gram entries are multiples of 1/4.
    gram = vec@vec.T
    assert (gram%4==0).all()
    slack16 = 9-(4*B+gram//4)**2
    g=lambda j:(p+j)%n
    pos=[(p,p),(p,g(1)),(p,g(-1)),(g(2),g(3)),(g(4),g(5)),(g(6),g(7))]
    neg=[(p,g(2)),(p,g(-2))]
    # Twice the slack = sum weights*positive products - 4*sum negative.
    chk = np.zeros((n,n),dtype=int)
    for (i,j),a in zip(pos,weights):
        chk[i,j]+=int(a)
    for i,j in neg:
        chk[i,j]-=4
    assert np.array_equal(4*(chk+chk.T),slack16)
    V.append([E[i]+E[j] for i,j in pos])
    A.append([E[i]+E[j] for i,j in neg])
V,A=np.array(V)[:,:,:-1],np.array(A)[:,:,:-1]

# Repeat the exact orientation/chord proof for these nine Frobenius
# slacks. Positive terms now have coefficients 1 or 2, negative ones 4.
P,S,grid,T=4096,2048,4,65
L=np.array([0]+[(j**P-1).bit_length() for j in range(1,S+1)])
U=[]
for j in range(T):
    target=1<<(160-j)
    y=isqrt(isqrt(target))
    y+=int(y**4<target)
    U.append((((1<<40)+y)**P-1).bit_length()-40*P)
U=np.array(U)
root=(0,T)
pp=np.arange(n)
stats=Counter()
def ray(H,r):
    scale=np.maximum(1,np.abs(H).max(axis=1))
    g=linprog(r/scale,A_eq=np.vstack(((H/scale[:,None]).T,np.ones(len(r)))),
              b_eq=[0]*(n-1)+[1],bounds=(0,None),method="highs")
    if not g.success or g.fun>=-1e-12:
        return None
    ids=np.flatnonzero(g.x>1e-12)
    Z=DomainMatrix.from_Matrix(Matrix(H[ids].T.tolist())).nullspace().to_Matrix()
    for y in Z.tolist():
        z=np.array([int(t) for t in y],dtype=object)
        if max(z)<=0:
            z=-z
        if min(z)>=0 and z@r[ids]<0 and all(z@H[ids]==0):
            stats["verified rays"]+=1
            return ids[z!=0]
    return None

def prove(mask):
    b=(mask>>pp)&1
    W=V-A[pp,b,None,:]
    d=A[pp,b]-A[pp,1-b]
    def visit(ab,h0):
        stats["nodes"]+=1
        lo,hi=np.array(ab).T
        ff=np.flatnonzero(hi<T)
        den=np.where(hi<T,hi-lo,1)
        slope=np.where(hi<T,U[np.minimum(hi,T-1)]-U[lo],0)
        intercept=den*U[lo]-lo*slope
        cg=grid*slope[:,None]*d/(P*den[:,None])
        cb=2+intercept/(P*den)
        lin=grid*np.vstack((-d,d[ff]))
        rhs=np.r_[-lo,hi[ff]]
        tags=list(pp)+list(ff)
        cache=[None,None]
        def eval_(x):
            if cache[0] is None or not np.array_equal(cache[0],x):
                h=x[:-1]; raw=W@h; mx=raw.max(axis=1)
                prob=weights*np.exp2(raw-mx[:,None]); tot=prob.sum(axis=1)
                prob/=tot[:,None]
                val=mx+np.log2(tot)-cb-cg@h
                gr=np.einsum("pq,pqi->pi",prob,W)-cg
                cache[0]=x.copy()
                cache[1]=(np.r_[x[-1]-val,x[-1]+(rhs-lin@h)/grid],
                          np.column_stack((-np.vstack((gr,lin/grid)),np.ones(n+len(lin)))))
            return cache[1]
        grad=np.r_[np.zeros(n-1),1.]
        opt=minimize(lambda x:x[-1],np.r_[h0,1.],jac=lambda x:grad,
                     constraints={"type":"ineq","fun":lambda x:eval_(x)[0],
                                  "jac":lambda x:eval_(x)[1]},
                     bounds=[(-140,140)]*(n-1)+[(None,None)],method="SLSQP",
                     options={"maxiter":100,"ftol":5e-11})
        h=opt.x[:-1]; hhs=[lin]; rrs=[rhs]
        for it in range(32):
            raw=W@h; mx=raw.max(axis=1)
            prob=weights*np.exp2(raw-mx[:,None]); tot=prob.sum(axis=1)
            lg=mx+np.log2(tot)
            prob*=S/tot[:,None]
            k=prob.astype(np.int64)
            order=np.argsort(k-prob,axis=1)
            k[pp[:,None],order]+=(np.arange(6)[None,:]<(S-k.sum(axis=1))[:,None])
            assert (k>=0).all() and (k.sum(axis=1)==S).all()
            ent=S*11*P-(k*L[k]).sum(axis=1)+P*k[:,1:].sum(axis=1)
            hhs.append(P*den[:,None]*np.einsum("pq,pqi->pi",k,W)-S*grid*slope[:,None]*d)
            rrs.append(S*(2*P*den+intercept)-den*ent)
            H=np.vstack(hhs); r=np.concatenate(rrs)
            g=np.maximum(1,np.gcd(np.gcd.reduce(np.abs(H),axis=1),np.abs(r)))
            H=H//g[:,None]; r=r//g
            if it or opt.x[-1]>1e-8:
                ids=ray(H,r)
                if ids is not None:
                    labels=tags+list(pp)*(it+1)
                    return "conflict",{(int(labels[j]),ab[labels[j]]) for j in ids}
            t=d@h
            if (lg-cb-cg@h).max()<2e-4 and (lin@h-rhs).max()<8e-4:
                gap=np.where((lo+1<hi)&(lo<T-1),lg-2-np.logaddexp2(0,-t),-1e10)
                p=int(np.argmax(gap))
                if gap[p]<1e-7:
                    return "point",np.r_[h,0.]
                a,bnd=ab[p]
                cut=min(T-1,bnd-1,max(a+1,int(round(grid*t[p]))))
                if ab[p]==root:
                    cut=min(20,max(6,cut))
                assert a<cut<bnd
                children=((a,cut),(cut,bnd))
                if grid*t[p]>cut:
                    children=children[::-1]
                uni=set()
                for new in children:
                    typ,res=visit(ab[:p]+(new,)+ab[p+1:],h)
                    if typ!="conflict" or (p,new) not in res:
                        return typ,res
                    uni|=res-{(p,new)}
                return "conflict",uni|{(p,ab[p])}
            norm=np.maximum(1,np.abs(H).max(axis=1))
            reg=np.column_stack((np.vstack((np.eye(n-1),-np.eye(n-1))),-np.ones(2*n-2)))
            lp=linprog(grad,A_ub=np.vstack((np.column_stack((H/norm[:,None],np.zeros(len(r)))),reg)),
                       b_ub=np.r_[r/norm,np.zeros(2*n-2)],bounds=(None,None),method="highs")
            if not lp.success:
                return "unresolved",None
            h=lp.x[:n-1]
        return "limit",None
    return visit((root,)*n,np.zeros(n-1))

full=(1<<n)-1
def rot(x,k):
    return ((x<<k)&full)|(x>>(n-k))
def rev(x):
    return int(format(x,"09b")[::-1],2)
live=set(range(full+1)); tried=set()
while live-tried:
    mask=min(live-tried)
    typ,res=prove(mask)
    if typ!="conflict":
        tried.update(rot(z,k) for z in (mask,full^rev(mask)) for k in range(n))
        print("unruled orientation",mask,typ,flush=True)
        if typ=="point":
            w=[max(1,round(10**9*float(y))) for y in np.exp2(res-max(res))]
            scores=[]
            for p in range(n):
                x=w[p:]+w[:p]
                scores.append(x[0]**2+2*x[0]*(x[1]+x[8])
                              +2*(x[2]*x[3]+x[4]*x[5]+x[6]*x[7])-4*x[0]*(x[2]+x[7]))
            print("integer witness for auxiliary test",w,"max twice-slack",max(scores),flush=True)
        continue
    assert all(ab==root for p,ab in res)
    u=sum(1<<p for p,ab in res); v0=u&mask
    for a,b in ((u,v0),(rev(u),rev(u^v0))):
        for k in range(n):
            live={m for m in live if m&rot(a,k)!=rot(b,k)}
    stats["verified orientation conflicts"]+=1
print("exactly excluded",512-len(live),"of 512; stats",dict(stats),flush=True)
if not live:
    print("Every imperfect lower-clique face has s+ <= 9 n^2/16, without using the earlier flag computation.")
```
