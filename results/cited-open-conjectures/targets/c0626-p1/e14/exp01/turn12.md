```python
from itertools import product, permutations
from functools import lru_cache
from math import comb
from time import monotonic
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix, csr_matrix, hstack, vstack

# Couple the split enumerators: the same projective plane of forms must
# contribute to the equations for ALL FOUR of its directions.
start=monotonic()
P=[(a,b,30-a-b) for a in range(11) for b in range(a,(30-a)//2+1)
   if (b-a)%3==(30-2*a-b)%3==0]
ix={p:i for i,p in enumerate(P)}
xy=np.array(list(product(range(3), repeat=2)))
powers=31**np.arange(9,dtype=np.int64)
def comps(n):
    return [(n-b-c,b,c) for b in range(n+1) for c in range(n-b+1)]
normals=[(1,0),(0,1),(1,1),(1,2)]
def perm(a,b,c,d,s,t):
    i,j=xy.T
    return np.argsort(3*((a*i+b*j+s)%3)+(c*i+d*j+t)%3)
aff=np.array([perm(a,b,c,d,s,t) for a,b,c,d,s,t in product(range(3),repeat=6)
              if (a*d-b*c)%3])
assert len(aff)==432
# Canonicalize a 3x3 cell histogram by its full affine orbit, not by its
# four one-dimensional marginals (which need not specify an orbit).
planes=set()
wt=powers[np.argsort(aff,axis=1)].T
for p in P[1:]:
    choices=[comps(n) for n in p]
    for j in [j for j,n in enumerate(p) if n][-2:]:
        choices[j]=[x for x in choices[j] if x<=x[1:]+x[:1] and x<=x[2:]+x[:2]]
    R=np.array(list(product(*choices)),dtype=np.int16)
    R=R[(R[:,:,1].sum(axis=1)+2*R[:,:,2].sum(axis=1))%3==0]
    ok=np.ones(len(R),bool)
    for a,b in normals[1:]:
        u=(xy@np.array([a,b]))%3
        z=np.sort(np.stack([R.reshape(-1,9)[:,u==j].sum(axis=1)
                            for j in range(3)],axis=1),axis=1)
        ok&=(z[:,0]*1024+z[:,1]*32+z[:,2]>=p[0]*1024+p[1]*32+p[2])
    R=R[ok].reshape(-1,9).astype(np.int64)
    for offset in range(0,len(R),512):
        planes.update(map(int,(R[offset:offset+512]@wt).min(axis=1)))
R=(np.array(sorted(planes))[:,None]//powers)%31
assert np.all(R.sum(axis=1)==30)
print("rank-two projection orbits",len(R),"elapsed",round(monotonic()-start,1),flush=True)

@lru_cache(None)
def char(x):
    u=np.zeros(31,np.int64);w=u.copy();u[0]=1
    for j,k in enumerate(x):
        for _ in range(k):
            rot=((u,w),(-w,u-w),(w-u,-u))
            U,W=u.copy(),w.copy()
            U[1:]+=rot[j][0][:-1];W[1:]+=rot[j][1][:-1]
            u,w=U,W
    return np.stack((u,w),axis=-1)
tab=np.zeros((31,31,31,31,2),np.int64)
for n in range(31):
    for x in comps(n):
        tab[x]=char(x)

# Save flag contributions as sparse rows. For fixed u, average over the
# label permutations preserving its sorted layer sizes, including ties.
entries={}
def add(key,ids,arr):
    entries.setdefault(key,[]).append((ids,arr))
for a,b in normals:
    c,d=(0,1) if a else (1,0)
    S=R[:,perm(a,b,c,d,0,0)].reshape(-1,3,3)
    sizes=S.sum(axis=2)
    order=np.argsort(sizes,axis=1,kind="stable")
    S=np.take_along_axis(S,order[:,:,None],axis=1)
    sizes=np.sort(sizes,axis=1)
    for ip,p in enumerate(P[1:],1):
        ids=np.flatnonzero(np.all(sizes==p,axis=1))
        if not len(ids):continue
        X=S[ids]
        grp=[g for g in permutations(range(3)) if tuple(p[j] for j in g)==p]
        def store(key,base,trace):
            add((ip,key,base),ids,trace)
        def coef(t):
            u,w=1,0
            for j,k in enumerate(t):
                Y=X[:,j,:]
                s,z=tab[Y[:,0],Y[:,1],Y[:,2],k].T
                u,w=u*s-w*z,u*z+w*s-w*z
            return 2*u-w
        done=set()
        for j,n in enumerate(p):
            if n<2 or n in done: continue
            done.add(n)
            js=[k for k in range(3) if p[k]==n]
            tr=np.zeros(len(ids),np.int64)
            for k in js:
                x,y,z=X[:,k,:].T
                tr+=2*(x*x+y*y+z*z-x*y-y*z-z*x-n)
            store(('pair',n),len(js)*n*(n-1),tr)
        for k in (3,6,9,12,15):
            seen=set()
            for i in range(min(k,p[0])+1):
                for j in range(min(k-i,p[1])+1):
                    t=(i,j,k-i-j)
                    if t[2]>p[2] or (j+2*t[2])%3 or t in seen:continue
                    orbit={tuple(t[h] for h in g) for g in grp}
                    if k==15:orbit|={tuple(n-h for n,h in zip(p,z)) for z in orbit}
                    seen.update(orbit)
                    base=sum(comb(p[0],x)*comb(p[1],y)*comb(p[2],z) for x,y,z in orbit)
                    tr=sum(coef(z) for z in orbit)
                    # k=3 and k=15 are absent; other counts nonnegative.
                    store((k,min(orbit)),base,tr)

print("global flag rows",len(entries),"elapsed",round(monotonic()-start,1),flush=True)
def matrix(d,extra):
    H=(3**(d-1)-1)//2
    rr=[];cc=[];vv=[];eq=[]
    for (ip,key,base),blocks in entries.items():
        required=key[0] in ('pair',3,15)
        if not extra and not required:continue
        i=len(eq)
        eq.append(required)
        for ids,tr in blocks:
            rr.append(np.full(len(ids),i));cc.append(ids);vv.append(H*tr+base)
    D=coo_matrix((np.concatenate(vv),(np.concatenate(rr),np.concatenate(cc))),
                 shape=(len(eq),len(R))).tocsr()
    D.eliminate_zeros()
    return D,np.array(eq)
def test(d,extra):
    D,eq=matrix(d,extra)
    # A two-direction fiber has affine rank <= d-2. In the squarefree
    # case the audited-by-integer-separation bounds from turn 11 are 18
    # at rank <=4 and 23 at rank <=5. Run both with and without this cut.
    for cellmax in (30,(18 if d==6 else 23)):
        good=R.max(axis=1)<=cellmax
        G=D[:,good].tocsr()
        ns=np.maximum(1,G.__abs__().max(axis=1).toarray().ravel())
        F=G.multiply((1/ns)[:,None]).tocsr()
        k,n=F.shape
        # Farkas: unrestricted coefficients on equations, nonnegative
        # on >=0 rows; strictly negative on every column is impossible.
        # Minimize a uniform upper bound, using delayed plane constraints.
        bounds=[(-1,1) if e else (0,1) for e in eq]+[(None,None)]
        rng=np.random.default_rng(108)
        chosen=rng.choice(n,min(350,n),replace=False)
        status="unresolved"
        for it in range(35):
            A=hstack((F[:,chosen].T,csr_matrix(-np.ones((len(chosen),1)))),format="csr")
            res=linprog(np.r_[np.zeros(k),1],A_ub=A,b_ub=np.zeros(len(chosen)),
                        bounds=bounds,method="highs",options={"time_limit":16})
            if not res.success:break
            if res.fun>=-1.e-9:
                status="no separating functional found";break
            y=res.x[:-1]
            vals=F.T@y
            if vals.max()<-1.e-7:
                z=[round(10**32*x/int(s)) for x,s in zip(y,ns)]
                # Avoid relying on sparse object-matrix support.
                assert all(a>=0 for a,e in zip(z,eq) if not e)
                exact=[0]*n
                for j,a in enumerate(z):
                    if a:
                        lo,hi=G.indptr[j:j+2]
                        for col,v in zip(G.indices[lo:hi],G.data[lo:hi]):
                            exact[col]+=a*int(v)
                if max(exact)<0:
                    status="EXACT exclusion (margin %d)"%(-max(exact))
                break
            viol=np.flatnonzero(vals>=-1.e-8)
            if not len(viol):break
            add=viol[np.argsort(vals[viol])[-220:]]
            chosen=np.union1d(chosen,add)
            if monotonic()-start>252:break
        print("squarefree rank",d,"nonnegative intermediate layers",extra,
              "cellmax",cellmax,"matrix",G.shape,"iterations",it+1,status,
              "elapsed",round(monotonic()-start,1),flush=True)
        if monotonic()-start>252:return
for extra in (False,True):
    for d in (7,6):
        if monotonic()-start<248:test(d,extra)
```
