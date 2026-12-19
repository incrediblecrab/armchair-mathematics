```python
from itertools import product
from functools import lru_cache
from math import comb
from time import monotonic
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix, csr_matrix, hstack, vstack, eye

# Center at ANY doubled site of T and remove both copies. The 28 residual
# columns span linearly (not necessarily affinely), sum to zero, and have
# no zero subsets of sizes 1,2,3,13,14,15. In particular 2 is forbidden
# because an opposite pair would make a cap line with the anchor. Marking
# the anchor makes the projection group GL(2,3), not AGL(2,3).
start=monotonic()
N=28
q=729
H=364
xy=np.array(list(product(range(3),repeat=2)))
powers=31**np.arange(9,dtype=np.int64)
def comps(n):
    return [(n-i-j,i,j) for i in range(n+1) for j in range(n-i+1)]
def perm(a,b,c,d):
    x,y=xy.T
    return np.argsort(3*((a*x+b*y)%3)+(c*x+d*y)%3)
gl=np.array([perm(a,b,c,d) for a,b,c,d in product(range(3),repeat=4)
             if (a*d-b*c)%3])
W=powers[np.argsort(gl,axis=1)].T
normals=[(1,0),(0,1),(1,1),(1,2)]
P=[(a,b,N-a-b) for a in range(N) for b in range((N-a)//2+1)
   if (N-a-2*b)%3==0]
ix={p:i for i,p in enumerate(P)}
lookup=np.full((29,29),-1,dtype=np.int16)
for i,(a,b,c) in enumerate(P):lookup[a,b]=i

# One nonzero row may be cyclically rotated via v -> v+t*u.
# Choose the least of the four direction types, then minimize over GL.
planes=set()
for ip,p in enumerate(P):
    choices=[comps(n) for n in p]
    j=1 if p[1] else 2
    choices[j]=[x for x in choices[j] if x==min(x,x[1:]+x[:1],x[2:]+x[:2])]
    R=np.array(list(product(*choices)),dtype=np.int16)
    R=R[(R[:,:,1].sum(axis=1)-R[:,:,2].sum(axis=1))%3==0].reshape(-1,9)
    ok=np.ones(len(R),bool)
    for a,b in normals[1:]:
        z=xy@np.array([a,b])%3
        k=[R[:,z==j].sum(axis=1) for j in range(3)]
        ok&=lookup[k[0],np.minimum(k[1],k[2])]>=ip
    R=R[ok].astype(np.int64)
    for i in range(0,len(R),512):
        planes.update(map(int,(R[i:i+512]@W).min(axis=1)))
R=np.array(sorted(planes))[:,None]//powers%31
assert np.all(R.sum(axis=1)==28) and np.all((R@xy)%3==0)
print("centered projection plane orbits",len(R),"direction types",len(P),flush=True)

@lru_cache(None)
def char(x):
    u=np.zeros(N+1,np.int64);w=u.copy();u[0]=1
    for j,k in enumerate(x):
        for _ in range(k):
            a,b=((u,w),(-w,u-w),(w-u,-u))[j]
            U,W=u.copy(),w.copy()
            U[1:]+=a[:-1];W[1:]+=b[:-1]
            u,w=U,W
    return np.stack((u,w),axis=-1)
tab=np.zeros((N+1,N+1,N+1,N+1,2),np.int64)
for s in range(N+1):
    for x in comps(s):tab[x]=char(x)

# Work with one row per conditioned profile, per forced-zero channel.
# This same coefficient matrix serves every remaining double count.
blocks=[[] for p in P]
dirs=[]
for a,b in normals:
    c,d=(0,1) if a else (1,0)
    S=R[:,perm(a,b,c,d)].reshape(-1,3,3).copy()
    sizes=S.sum(axis=2)
    flip=sizes[:,1]>sizes[:,2]
    S[flip]=S[flip][:,[0,2,1]]
    sizes=S.sum(axis=2)
    vv=lookup[sizes[:,0],sizes[:,1]]
    assert min(vv)>=0
    dirs.append(vv)
    for ip,p in enumerate(P):
        ids=np.flatnonzero(vv==ip)
        if not len(ids):continue
        X=S[ids]
        def coef(t):
            u,w=1,0
            for j,k in enumerate(t):
                Y=X[:,j,:]
                e,f=tab[Y[:,0],Y[:,1],Y[:,2],k].T
                u,w=u*e-w*f,u*f+w*e-w*f
            return 2*u-w
        tr=0
        for j,k in enumerate(p):
            x,y,z=X[:,j,:].T
            tr+=2*(x*x+y*y+z*z-x*y-y*z-z*x-k)
        vals=[H*tr+sum(k*(k-1) for k in p)]
        seen=set()
        for k in (1,2,3,13,14):
            for t in comps(k):
                if t in seen or any(i>j for i,j in zip(t,p)) or (t[1]-t[2])%3:
                    continue
                orb={t}
                if p[1]==p[2]:orb.add((t[0],t[2],t[1]))
                if k==14:orb|={tuple(j-i for j,i in zip(p,z)) for z in orb}
                seen.update(orb)
                base=sum(comb(p[0],i)*comb(p[1],j)*comb(p[2],l) for i,j,l in orb)
                vals.append(H*sum(coef(z) for z in orb)+base)
        blocks[ip].append((ids,np.stack(vals)))
dirs=np.stack(dirs,axis=1)

# First propagate local flag impossibility using the common plane list.
# All equations are homogeneous in the plane counts. A negative integer
# combination on every possible column is an exact certificate.
def local(D):
    if not D.shape[1]:return True
    D=D[np.any(D!=0,axis=1)]
    if not len(D):return False
    if np.any(D.max(axis=1)<0) or np.any(D.min(axis=1)>0):return True
    den=np.maximum(1,np.abs(D).max(axis=1))
    G=D/den[:,None]
    F=np.vstack((G,-G));k,n=F.shape
    r=linprog(np.r_[np.zeros(n),1.],A_ub=np.c_[-F,-np.ones(k)],
              b_ub=np.zeros(k),A_eq=[np.r_[np.ones(n),0]],b_eq=[1],
              bounds=(0,None),method="highs")
    if not r.success or r.fun<=1e-8:return False
    y=-r.ineqlin.marginals
    weights=[round(10**32*(a-b)/int(s)) for a,b,s in zip(y[:len(D)],y[len(D):],den)]
    ex=sum(w*x.astype(object) for w,x in zip(weights,D) if w)
    return max(ex)<0

def test(b,seconds):
    # b includes the removed doubled anchor. Apply the previously proved
    # rank-five bound to the ORIGINAL 30 indexed terms in each plane cell.
    full=R.copy();full[:,0]+=2
    cap=[23,23,24,24,25,25]
    need=np.full(full.shape,99,np.int16)
    for k in range(b,-1,-1):
        need[(full<=cap[k])&(2*k<=full)]=k
    need[:,0]=np.maximum(need[:,0],1)
    good=need.sum(axis=1)<=b
    live=np.ones(len(P),bool)
    rounds=[]
    while True:
        bad=[]
        for ip in np.flatnonzero(live):
            cols=[v[:,good[i]] for i,v in blocks[ip]]
            if not cols:bad.append(ip);continue
            D=np.concatenate(cols,axis=1)
            D[0]-=2*(b-1)*q
            if local(D):bad.append(ip)
        if not bad:break
        live[bad]=False
        good &= np.all(live[dirs],axis=1)
        rounds.append(len(bad))
        if not np.any(good):break
    print("original doubles",b,"local exclusions by round",rounds,"remaining planes",
          int(good.sum()),"elapsed",round(monotonic()-start,1),flush=True)
    if not np.any(good):return
    rr=[];cc=[];vv=[];offset=0
    ci=np.cumsum(good)-1
    for ip in np.flatnonzero(live):
        for ids,vals in blocks[ip]:
            keep=good[ids]
            V=vals[:,keep].copy()
            V[0]-=2*(b-1)*q
            x,y=np.nonzero(V)
            rr.append(offset+x);cc.append(ci[ids[keep]][y]);vv.append(V[x,y])
        offset+=blocks[ip][0][1].shape[0]
    D=coo_matrix((np.concatenate(vv),(np.concatenate(rr),np.concatenate(cc))),
                 shape=(offset,int(good.sum()))).tocsr()
    D.eliminate_zeros()
    D=D[np.diff(D.indptr)>0]
    scale=D.__abs__().max(axis=1).toarray().ravel()
    F=D.multiply((1/scale)[:,None]).tocsr()
    # Restrict the phase-I primal to a growing pool of plane columns.
    # Any dual vector is evaluated on ALL columns before certifying.
    rng=np.random.default_rng(20261203)
    k,n=F.shape
    chosen=np.sort(rng.choice(n,min(1100,n),replace=False))
    end=monotonic()+seconds
    verdict="unresolved"
    for it in range(35):
        if monotonic()>=end:break
        G=F[:,chosen].tocsr();h=len(chosen)
        r=linprog(np.r_[np.zeros(h),np.ones(2*k)],
                  A_eq=vstack([hstack([G,eye(k),-eye(k)]),
                               csr_matrix(np.r_[np.ones(h),np.zeros(2*k)][None,:])]),
                  b_eq=np.r_[np.zeros(k),1],bounds=(0,None),method="highs",
                  options={"time_limit":max(0.1,end-monotonic())})
        if not r.success:break
        if r.fun<=1.e-8:
            verdict="relaxed LP passes";break
        y=r.eqlin.marginals[:k]
        val=F.T@y
        if val.max()<-1.e-8:
            w=[round(10**32*z/int(s)) for z,s in zip(y,scale)]
            ex=[0]*n
            for j,z in enumerate(w):
                if z:
                    lo,hi=D.indptr[j:j+2]
                    for i,t in zip(D.indices[lo:hi],D.data[lo:hi]):ex[i]+=z*int(t)
            if max(ex)<0:verdict="EXACT exclusion, margin "+str(-max(ex))
            break
        # Diversify the violations, rather than adding many near-identical planes.
        bad=np.flatnonzero(val>=-1.e-8)
        if not len(bad):break
        new=np.r_[bad[np.argsort(val[bad])[-90:]],
                  rng.choice(bad,min(160,len(bad)),replace=False)]
        chosen=np.union1d(chosen,new)
    print("doubles",b,"global matrix",D.shape,"columns used",len(chosen),
          "iterations",it+1,verdict,"elapsed",round(monotonic()-start,1),flush=True)

for b in (1,5,2,3,4):
    left=270-(monotonic()-start)
    if left<12:break
    test(b,min(41,left-8))
```
