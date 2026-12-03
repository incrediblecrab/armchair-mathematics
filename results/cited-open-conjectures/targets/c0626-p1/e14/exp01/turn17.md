```python
from itertools import product, permutations
from functools import lru_cache
from math import comb
from time import monotonic
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix, csr_matrix, hstack, vstack, eye

# Couple the flags from all four directions on each actual projection plane.
# Extend the squarefree calculation to repeated pairs, and to the marked-triple
# residual with three nine-atoms. Solver suggestions are checked over Z.
start=monotonic()
xy=np.array(list(product(range(3),repeat=2)))
powers=31**np.arange(9,dtype=np.int64)
def perm(a,b,c,d,s,t):
    i,j=xy.T
    return np.argsort(3*((a*i+b*j+s)%3)+(c*i+d*j+t)%3)
aff=np.array([perm(a,b,c,d,s,t) for a,b,c,d,s,t in product(range(3),repeat=6)
              if (a*d-b*c)%3])
W=powers[np.argsort(aff,axis=1)].T
normals=[(1,0),(0,1),(1,1),(1,2)]
def comps(n):
    return [(n-b-c,b,c) for b in range(n+1) for c in range(n-b+1)]
@lru_cache(None)
def char(x):
    u=np.zeros(31,np.int64);w=u.copy();u[0]=1
    for j,k in enumerate(x):
        for _ in range(k):
            a,b=((u,w),(-w,u-w),(w-u,-u))[j]
            U,W=u.copy(),w.copy()
            U[1:]+=a[:-1];W[1:]+=b[:-1]
            u,w=U,W
    return np.stack((u,w),axis=-1)
tab=np.zeros((31,31,31,31,2),np.int64)
for s in range(31):
    for x in comps(s):tab[x]=char(x)

@lru_cache(None)
def build(n):
    P=sorted({tuple(sorted(x)) for x in comps(n) if (x[1]-x[2])%3==0})
    planes=set()
    for p in P[1:]:
        choices=[comps(k) for k in p]
        for j in [j for j,k in enumerate(p) if k][-2:]:
            choices[j]=[x for x in choices[j] if x==min(x,x[1:]+x[:1],x[2:]+x[:2])]
        S=np.array(list(product(*choices)),dtype=np.int16)
        S=S[(S[:,:,1].sum(axis=1)-S[:,:,2].sum(axis=1))%3==0].reshape(-1,9)
        ok=np.ones(len(S),bool)
        for a,b in normals[1:]:
            z=(xy@np.array([a,b]))%3
            k=np.sort(np.stack([S[:,z==j].sum(axis=1) for j in range(3)],axis=1),axis=1)
            ok&=(k[:,0]*1024+k[:,1]*32+k[:,2]>=p[0]*1024+p[1]*32+p[2])
        S=S[ok].astype(np.int64)
        for i in range(0,len(S),384):
            planes.update(map(int,(S[i:i+384]@W).min(axis=1)))
    R=np.array(sorted(planes))[:,None]//powers%31
    assert np.all(R.sum(axis=1)==n)
    H=364 # (3^(7-1)-1)/2 projective planes through any fixed direction
    entries={}
    layers=[]
    for a,b in normals:
        c,d=(0,1) if a else (1,0)
        S=R[:,perm(a,b,c,d,0,0)].reshape(-1,3,3)
        sizes=S.sum(axis=2)
        S=np.take_along_axis(S,np.argsort(sizes,axis=1)[:,:,None],axis=1)
        sizes=np.sort(sizes,axis=1)
        layers.append(sizes)
        for ip,p in enumerate(P[1:],1):
            ids=np.flatnonzero(np.all(sizes==p,axis=1))
            if not len(ids):continue
            X=S[ids]
            def put(key,col):
                entries.setdefault((ip,key),[]).append((ids,col))
            def coef(t):
                u,w=1,0
                for j,k in enumerate(t):
                    Y=X[:,j,:]
                    s,z=tab[Y[:,0],Y[:,1],Y[:,2],k].T
                    u,w=u*s-w*z,u*z+w*s-w*z
                return 2*u-w
            put(("mass",),np.ones(len(ids),np.int64))
            for h in sorted(set(p)):
                if h<2:continue
                js=[j for j in range(3) if p[j]==h]
                tr=0
                for j in js:
                    x,y,z=X[:,j,:].T
                    tr+=2*(x*x+y*y+z*z-x*y-y*z-z*x-h)
                put(("pair",h),H*tr+len(js)*h*(h-1))
            grp=[g for g in permutations(range(3)) if tuple(p[j] for j in g)==p]
            for k in ((3,15) if n==30 else (3,6,12)):
                seen=set()
                for t in comps(k):
                    if any(i>j for i,j in zip(t,p)) or (t[1]-t[2])%3 or t in seen:continue
                    orb={tuple(t[j] for j in g) for g in grp}
                    if k*2==n:orb|={tuple(j-i for j,i in zip(p,z)) for z in orb}
                    seen.update(orb)
                    base=sum(comb(p[0],x)*comb(p[1],y)*comb(p[2],z) for x,y,z in orb)
                    put((k,min(orb)),H*sum(coef(z) for z in orb)+base)
    keys=list(entries)
    rr=[];cc=[];vv=[]
    for i,key in enumerate(keys):
        for ids,vals in entries[key]:
            rr.append(np.full(len(ids),i));cc.append(ids);vv.append(vals)
    D=coo_matrix((np.concatenate(vv),(np.concatenate(rr),np.concatenate(cc))),
                 shape=(len(keys),len(R))).tocsr()
    D.eliminate_zeros()
    print("built length",n,"planes",len(R),"raw rows",len(keys),flush=True)
    return R,np.stack(layers,axis=1),keys,D

def test(n,b,seconds):
    R,layers,keys,D=build(n)
    # Bounds are on indexed terms in a rank-five cell / rank-six layer.
    cell=([23,23,24,24,25,25] if n==30 else [18,19,19,19,19,19])
    layer=([30]*6 if n==30 else [23,24,24,24,24,24])
    def need(V,B):
        out=np.full(V.shape,99,np.int16)
        for k in range(b,-1,-1):
            ok=(2*k<=V)&(V<=B[k])
            out[ok]=k
        return out
    good=(need(R,cell).sum(axis=1)<=b)&np.all(need(layers,layer).sum(axis=2)<=b,axis=1)
    G=D[:,good]
    rows=[];eq=[]
    for ip in sorted(set(i for i,k in keys)):
        mass=next(j for j,(i,k) in enumerate(keys) if i==ip and k==("mass",))
        pairs=[j for j,(i,k) in enumerate(keys) if i==ip and k[0]=="pair"]
        other=[j for j,(i,k) in enumerate(keys) if i==ip and isinstance(k[0],int)]
        rows.append(G[other]);eq.extend([True]*len(other))
        if b:
            rows.append(sum((G[j] for j in pairs),csr_matrix((1,G.shape[1]),dtype=np.int64))
                        -2*b*729*G[mass])
            eq.append(True)
        rows.append(G[pairs]);eq.extend([not b]*len(pairs))
    G=vstack(rows,format="csr");G.eliminate_zeros()
    keep=np.diff(G.indptr)>0
    G=G[keep];eq=np.array(eq)[keep]
    scales=G.__abs__().max(axis=1).toarray().ravel()
    F=G.multiply((1/scales)[:,None]).tocsr()
    # L1 phase I with a feasible basis (also returns a candidate separator
    # at a time limit if the dual vector is made available).
    J=vstack([F,-F[eq]],format="csr")
    m,h=J.shape
    A=hstack([-J,-eye(m)],format="csr")
    res=linprog(np.r_[np.zeros(h),np.ones(m)],A_ub=A,b_ub=np.zeros(m),
                A_eq=csr_matrix(np.r_[np.ones(h),np.zeros(m)][None,:]),b_eq=[1],
                bounds=(0,None),method="highs-ipm",
                options={"time_limit":seconds,"ipm_optimality_tolerance":1e-8})
    verdict="unresolved: "+str(res.message).split("(")[0]
    if res.success and res.fun<1e-7:verdict="LP passes (not an object)"
    if res.ineqlin.marginals is not None and res.fun>1e-8:
        y=-res.ineqlin.marginals[:len(eq)].copy()
        y[eq]+=res.ineqlin.marginals[len(eq):]
        z=[round(10**36*x/int(s)) for x,s in zip(y,scales)]
        if all(a>=0 for a,e in zip(z,eq) if not e):
            exact=[0]*h
            for i,a in enumerate(z):
                if a:
                    lo,hi=G.indptr[i:i+2]
                    for j,v in zip(G.indices[lo:hi],G.data[lo:hi]):
                        exact[j]+=a*int(v)
            if max(exact)<0:
                verdict="EXACT exclusion; nonzero multipliers %d; margin %d"%(
                    sum(a!=0 for a in z),-max(exact))
    print("rank 7 length",n,"doubles",b,"matrix",G.shape,verdict,
          "elapsed",round(monotonic()-start,1),flush=True)

for n,b in [(27,0),(27,5),(30,1),(30,5),(27,1),(27,2),(27,3),(27,4),
            (30,2),(30,3),(30,4),(30,0)]:
    left=270-(monotonic()-start)
    if left<5:break
    test(n,b,min(27,left))
```
