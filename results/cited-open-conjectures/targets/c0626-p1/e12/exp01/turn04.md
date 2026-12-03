```python
from itertools import product, permutations
from collections import Counter
from functools import lru_cache
from math import comb, factorial
from time import monotonic
import numpy as np
from scipy.optimize import linprog

# Keep the three singleton layers separate even inside each nine-subset.
# lambda is affine, zero on the doubles. For a lambda-balanced split,
# the discrepancy is in ker(lambda) in Q, of dimension THREE. Its 13
# character directions come from pencils {h,h+lambda,h+2lambda}.
# All three representatives give exactly the same character for this split.
def comps(n):
    return [(n-i-j,i,j) for i in range(n+1) for j in range(n-i+1)]

@lru_cache(None)
def charpoly(w):
    # Coefficients of prod(1+x*omega^i)^w_i, written A+B*omega.
    A,B=[1],[0]
    for i in range(3):
        for _ in range(w[i]):
            V=[(a,b) if i==0 else (-b,a-b) if i==1 else (b-a,-a)
               for a,b in zip(A,B)]
            A=[x+y for x,y in zip(A+[0],[0]+[v[0] for v in V])]
            B=[x+y for x,y in zip(B+[0],[0]+[v[1] for v in V])]
    return np.array([A,B],dtype=np.int64)

def mul(a,b,c,d):
    return a*c-b*d,a*d+b*c-b*d

def mweight(d):
    odd=[i for i in range(3) if d[i]%2]
    if len(odd)!=1: return 0,-1
    u=odd[0]
    m=d[u]
    for i,n in enumerate(d):
        t=n-(i==u)
        m*=factorial(t)//(2**(t//2)*factorial(t//2))
    return m,u

ds=sorted({tuple(sorted(x,reverse=True)) for x in comps(7)}-{(7,0,0)})
mass=[len(set(permutations(d)))*factorial(7)//
      (6*factorial(d[0])*factorial(d[1])*factorial(d[2])) for d in ds]
assert sum(mass)==364 and sum(n*mweight(d)[0] for d,n in zip(ds,mass))==105*13
excluded={(1,15,0),(10,6,0),(12,2,2),(11,4,1)}
profiles=[(c,a,b) for c in range(16) for a in range(17-c)
          for b in [16-c-a] if a>=b and (a-b)%3==0 and (c,a,b) not in excluded]
profiles.sort(key=lambda p:-max(p))
start=monotonic()
for p in profiles:
    c,a,b=p
    # l=2 covers l=0 by complementation; l=1 may likewise be halved.
    splits=[(l,k) for l in (1,2) for k in product(*(range(v+1) for v in p))
            if sum(k)==9-l and (k[1]-k[2])%3==0
            and (l!=1 or k<=tuple(v-i for v,i in zip(p,k)))]
    B=[comb(c,k[0])*comb(a,k[1])*comb(b,k[2]) for l,k in splits]
    # First moments: pair and triple coincidences WITHIN each layer,
    # including mixed doubles/layer-zero singletons. Last two count
    # rainbow-layer triples whose h-values sum to zero. Their vector sum
    # belongs to ker(lambda) and is nonzero by the cap condition.
    rhs=[121*comb(v,2) for v in p]+[40*comb(v,3) for v in p]+[
        121*7*c,40*comb(7,2)*c,40*7*comb(c,2),121*c*a*b,121*7*a*b]
    rhs+= [-105*n for n in B]
    tabs=[np.array(comps(v),dtype=np.int64) for v in p]
    ids=np.array(list(product(*(range(len(t)) for t in tabs))),dtype=np.int64)
    allW=np.stack([t[ids[:,i]] for i,t in enumerate(tabs)],axis=1)
    # Choose the lexicographically least of h+j*lambda in each pencil.
    enc=np.array([17**i for i in range(5,-1,-1)],dtype=np.int64)
    def code(j):
        return np.concatenate([np.roll(allW[:,i,:],j*i,axis=1)
                               for i in (1,2)],axis=1)@enc
    canonical=(code(0)<=code(1))&(code(0)<=code(2))
    residue=(allW[:,:,1]-allW[:,:,2]).sum(axis=1)%3
    K=[np.stack([charpoly(tuple(map(int,w))) for w in t]) for t in tabs]
    mats=[]
    for d in ds:
        dt=np.array(d)
        sel=canonical&(residue==(d[1]-d[2])%3)
        W=allW[sel]
        I=ids[sel]
        assert len(W)
        v2=W*(W-1)//2
        v3=v2*(W-2)//3
        M=list(v2.sum(axis=2).T)+list(v3.sum(axis=2).T)
        M += [W[:,0]@dt,W[:,0]@(dt*(dt-1)//2),v2[:,0]@dt]
        M += [sum(z0[...,i]*W[:,1,j]*W[:,2,(-i-j)%3]
                  for i,j in product(range(3),repeat=2))
              for z0 in (W[:,0],dt)]
        m,u=mweight(d)
        for l,k in splits:
            if not m:
                M.append(np.zeros(len(W),dtype=np.int64))
                continue
            x,y=K[0][I[:,0],:,k[0]].T
            for i in (1,2):
                x,y=mul(x,y,*K[i][I[:,i],:,k[i]].T)
            target=((1-l)*u+2*(d[1]+2*d[2]))%3
            # trace((x+y*omega)*omega^(-target))
            tr=(2*x-y if target==0 else 2*y-x if target==1 else -x-y)
            M.append(m*tr)
        mats.append(np.unique(np.stack(M,axis=1),axis=0).T.copy())

    # If all 105 matchings fail, for EACH split k the character-inversion
    # numerator 105*B_k + sum_h m_h*trace_h(k) must be zero.
    # Optimize a separator by generating columns; verify with ALL columns
    # using only integers, never accepting a floating infeasibility status.
    rhs=np.array(rhs,dtype=np.int64)
    for i,M in enumerate(mats):
        ref=M[:,0].copy()
        rhs-=mass[i]*ref
        mats[i]=M-ref[:,None]
    scale=np.maximum(1,np.maximum(np.abs(rhs),np.max(
        np.stack([np.max(np.abs(M),axis=1) for M in mats]),axis=0)))
    keep=np.array([bool(v) or any(np.any(M[i]) for M in mats)
                   for i,v in enumerate(rhs)])
    R=rhs[keep]
    F=[M[keep] for M in mats]
    scale=scale[keep]
    G=[M/scale[:,None] for M in F]
    r=R/scale
    active=[{0} for _ in ds]
    status="iteration limit"
    for it in range(150):
        lens=[len(s) for s in active]
        A=np.concatenate([g[:,sorted(s)] for g,s in zip(G,active)],axis=1)
        E=np.repeat(np.eye(len(ds)),lens,axis=1)
        N=A.shape[1]
        A2=np.row_stack([A,-A])
        rem=275-(monotonic()-start)
        if rem<2:
            status="time limit"; break
        res=linprog(np.r_[np.zeros(N),1.],
                    A_ub=np.column_stack([A2,-np.ones(len(A2))]),b_ub=np.r_[r,-r],
                    A_eq=np.column_stack([E,np.zeros(len(ds))]),b_eq=mass,
                    bounds=(0,None),method="highs-ds",options={"time_limit":min(8,rem)})
        if not res.success: status=res.message; break
        if res.fun<1e-8: status="relaxation feasible"; break
        z=-res.ineqlin.marginals
        v=z[:len(r)]-z[len(r):]
        iv=np.array([int(round(float(x)*10**19/int(s))) for x,s in zip(v,scale)],
                    dtype=object)
        # Integer range bound to accelerate the certificate where safe.
        if sum(abs(int(q))*int(max(abs(R[j]),max(np.abs(f[j]).max() for f in F)))
               for j,q in enumerate(iv)) < 2**62:
            iv=iv.astype(np.int64)
        vals=[iv@f for f in F]
        lb=-sum(int(x)*int(y) for x,y in zip(iv,R))+sum(
            n*int(vv.min()) for n,vv in zip(mass,vals))
        if lb>0:
            status="EXCLUDED, exact margin "+str(lb); break
        old=sum(lens)
        for s,vv in zip(active,vals):
            # Add several genuinely improving columns from each simplex.
            bound=min(vv[i] for i in s)
            ix=np.flatnonzero(vv<bound)
            if len(ix):
                chosen=ix[np.argsort(vv[ix],kind="stable")[:8]]
                s.update(map(int,chosen))
        if sum(map(len,active))==old:
            status="stalled, no certificate"; break
    print(p,"splits",len(splits),"columns",sum(f.shape[1] for f in F),
          "rounds",it+1,status,flush=True)
    if monotonic()-start>273: break
```
