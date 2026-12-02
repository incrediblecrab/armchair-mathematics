```python
import os
for k in ("OPENBLAS_NUM_THREADS","OMP_NUM_THREADS","MKL_NUM_THREADS"):
    os.environ[k]="1"
from itertools import combinations as C, permutations, product
from fractions import Fraction as F
from math import lcm
import time
import numpy as np
import networkx as nx
from scipy import sparse
from scipy.optimize import linprog

# Test full PSD blocks in small feature spaces (not just squares involving
# two features). Include a rootless four-vertex block. A successful small
# block system would make the already exact degree-eight proof more portable.
start=time.monotonic()
def canon(g):
    def rec(P):
        while True:
            ms=[sum(1<<j for j in c) for c in P]; Q=[]
            for c in P:
                b={}
                for i in c:
                    b.setdefault(tuple((g[i]&m).bit_count() for m in ms),[]).append(i)
                Q.extend(b[k] for k in sorted(b))
            if len(Q)==len(P): break
            P=Q
        for j,c in enumerate(P):
            reps=[]
            for x in c:
                if all((g[x]^g[z]) & ~((1<<x)|(1<<z)) for z in reps): reps.append(x)
            if len(reps)>1:
                return min(rec(P[:j]+[[x],[z for z in c if z!=x]]+P[j+1:]) for x in reps)
        p=sum(P,[])
        return tuple(sum(((g[i]>>z)&1)<<j for j,z in enumerate(p)) for i in p)
    return rec([list(range(len(g)))])
gs=set()
for G in nx.graph_atlas_g():
    if len(G)!=7 or any(len(k)>=4 for k in nx.find_cliques(G)): continue
    g=tuple(sum(1<<j for j in G[i]) for i in range(7))
    tri=[sum(1<<i for i in c) for c in C(range(7),3) if all(g[i]>>j&1 for i,j in C(c,2))]
    for m in range(128):
        if not any(t&m==t for t in tri):
            gs.add(canon(tuple(q+(((m>>i)&1)<<7) for i,q in enumerate(g))+(m,)))
gs=sorted(gs); ng=len(gs); assert ng==6431
E=list(C(range(8),2)); ix={e:i for i,e in enumerate(E)}
def pos(i,j): return ix[min(i,j),max(i,j)]
A=np.array([sum(((g[i]>>j)&1)<<k for k,(i,j) in enumerate(E)) for g in gs],np.uint32)
tight=np.array([all((g[i]>>j)&1 or g[i]==g[j] for i,j in E) for g in gs])
fc=[0,0,45,50,-31,-25,16,3,-2]
terms=[]
for k in range(2,9):
    mm=[]
    for c in C(range(8),k):
        if k==2: mm.append(1<<pos(*c)); continue
        for t in permutations(c[1:]):
            if t[0]>t[-1]: continue
            h=(c[0],)+t
            mm.append(sum(1<<pos(h[j-1],h[j]) for j in range(k)))
    M=np.array(mm,np.uint32)
    count=np.concatenate([((a[:,None]&M)==M).sum(axis=1) for a in np.array_split(A,50)])
    terms.append((F(fc[k]*3**k,45*len(M)),count))
L=lcm(*(q.denominator for q,_ in terms))
ri=4*L-sum(int(q*L)*c for q,c in terms)
target=ri/L-1e-4*(~tight)

blocks=[]
for roots in (0,2):
    nv=(8+roots)//2
    es=list(C(range(nv),2)); ixv={e:i for i,e in enumerate(es)}
    def rel(m,p):
        return sum(((m>>ixv[tuple(sorted((p[x],p[z])))])&1)<<i for i,(x,z) in enumerate(es))
    perm=[tuple(range(roots))+p for p in permutations(range(roots,nv))]
    orb=[tuple(sorted(set(rel(m,p) for p in perm))) for m in range(1<<len(es))]
    bad=[sum(1<<ixv[e] for e in C(c,2)) for c in C(range(nv),4)]
    flags=sorted({min(orb[m]) for m in range(1<<len(es)) if not any(m&t==t for t in bad)},
                 key=lambda m:((m&1) if roots else 0,m))
    fi={m:i for i,m in enumerate(flags)}
    lu=np.array([fi.get(min(z),-1) for z in orb]); nf=len(flags)
    cc=[]
    for root in permutations(range(8),roots):
        rem=set(range(8))-set(root); V={}
        for t in C(sorted(rem),nv-roots):
            p=root+t
            V[t]=lu[sum((((A>>pos(p[i],p[j]))&1)<<k) for k,(i,j) in enumerate(es))]
        cc.extend((v*nf+V[tuple(sorted(rem-set(t)))]).astype(np.int32) for t,v in V.items())
    code=np.array(cc).T.copy()
    P=sparse.csr_matrix((np.ones(code.size,np.int32),code.ravel(),
                         np.arange(ng+1,dtype=np.int32)*len(cc)),shape=(ng,nf*nf))
    P.sum_duplicates(); del cc,code
    flags=np.array(flags)
    for b in (range(2) if roots else (0,)):
        I=np.flatnonzero(flags%2==b) if roots else np.arange(nf)
        PI=P[:,(I[:,None]*nf+I).ravel()].tocsr()
        v=np.zeros(nf,int)
        for ex in product(range(3),repeat=nv-roots):
            col=((0,b) if roots else ())+ex
            v[lu[sum(int(col[i]!=col[j])<<k for k,(i,j) in enumerate(es))]]+=1
        w=v[I]
        if not roots:
            D=w.sum()*np.eye(nf,dtype=int)-np.tile(w,(nf,1))
            blocks.append((PI,D[:,:-1],[-1]*(nf-1)))
            continue
        def mode(m):
            deg=[sum(bool(m&(1<<k)) for k,e in enumerate(es) if i in e) for i in range(nv)]
            free=sum(d>0 for d in deg[roots:])
            path=(sum(d==1 for d in deg)==2 and max(deg)<=2 and
                  nx.is_connected(nx.Graph([e for k,e in enumerate(es) if m&(1<<k)])))
            if free<=1 or (path and deg[0]==deg[1]==1): return 0
            if path: return 1
            if free<=2: return 2
            if m.bit_count()<=4: return 3
            return 4
        pats=sorted({min(o) for o in orb if min(o) and not(min(o)&1)},key=lambda m:(mode(m),m))
        for parity in (1,-1):
            V=[]; modes=[]; orth=[]
            for m in pats:
                s=min(orb[rel(m,(1,0,2,3,4))])
                if s<m: continue
                def feature(m):
                    return sum(((flags[I]&z)==z).astype(int) for z in orb[m])
                c=feature(m)+parity*feature(s); c=w.sum()*c-w@c
                d=np.gcd.reduce(abs(c))
                if not d: continue
                c//=d; u=c.astype(float)
                for q in orth: u-=q*(q@u)
                if np.linalg.norm(u)<1e-7: continue
                orth.append(u/np.linalg.norm(u)); V.append(c); modes.append(mode(m))
            blocks.append((PI,np.array(V).T,modes))

# Work in QR-orthonormalized feature coordinates. For each admitted stage,
# precompute the Gram columns on all 6431 graphs, then price PSD directions
# by tiny eigensolves rather than repeating full flag-product contractions.
for stage in range(5):
    if time.monotonic()-start>210: break
    systems=[]
    for P,V,levels in blocks:
        n=sum(z<=stage for z in levels)
        if stage==4: n=min(n,42)
        X=np.linalg.qr(V[:,:n].astype(float))[0]
        ids=np.tril_indices(n)
        # Sparse matrix times modest batches; cache only one triangular half.
        vals=[]
        for j in range(0,len(ids[0]),24):
            h,k=ids[0][j:j+24],ids[1][j:j+24]
            m=(X[:,None,h]*X[None,:,k]).reshape(X.shape[0]**2,-1)
            vals.append(P@m)
        G=np.column_stack(vals)
        systems.append((G,ids,n))
    print("stage",stage,"block sizes",[z[2] for z in systems],"setup seconds",
          round(time.monotonic()-start,1),flush=True)
    W=np.flatnonzero(tight)
    cols=np.empty((ng,0)); stagnant=0
    for it in range(160):
        nc=cols.shape[1]
        lp=linprog([1]+[0]*nc,A_ub=np.c_[-np.ones(len(W)),cols[W]],
                   b_ub=target[W],bounds=(0,None),method="highs-ds",
                   options={"primal_feasibility_tolerance":1e-8,"dual_feasibility_tolerance":1e-8})
        assert lp.success,lp.message
        de=lp.x[0]; x=lp.x[1:]; sl=target+de-cols@x
        if it%15==0 or (de<1e-8 and sl.min()>-1e-7):
            print("  it",it,"delta",round(de,8),"worst missing row",round(sl.min(),7),
                  "columns",nc,"time",round(time.monotonic()-start,1),flush=True)
        if de<1e-8 and sl.min()>-1e-7:
            print("FULL PSD FEASIBLE at stage",stage,flush=True)
            break
        if time.monotonic()-start>245: break
        mu=-lp.ineqlin.marginals
        act=W[(mu>1e-9)|(sl[W]<5e-6)|tight[W]]
        W0=W
        if len(W)>750: W=np.union1d(act,np.argsort(sl)[:150])
        viol=np.flatnonzero(sl < -2e-8)
        if len(viol): W=np.union1d(W,viol[np.argsort(sl[viol])[:50]])
        more=[]; mine=0.
        if de>1e-8 or not len(viol):
            for G,(h,k),n in systems:
                M=np.zeros((n,n)); M[h,k]=mu@G[W0]; M[k,h]=M[h,k]
                ev,U=np.linalg.eigh(M); mine=min(mine,ev[0])
                for j in range(min(7,n)):
                    if ev[j]>-3e-8: break
                    u=U[:,j]
                    col=G@((1+(h!=k))*u[h]*u[k])
                    more.append(col/max(abs(col)))
            if more: cols=np.column_stack([cols]+more)
        # Only screen feature dimensions here, not numerical optimal values.
        if it>14 and de>0.005 and not len(viol) and mine>-0.0005*de:
            stagnant+=1
        else: stagnant=0
        if (not more and not len(viol)) or stagnant==3: break
        if cols.shape[1]>245:
            keep=np.unique(np.r_[np.flatnonzero(x>1e-10),np.arange(max(0,nc-45),cols.shape[1])])
            cols=cols[:,keep]
    print("  last objective",de,"worst missing row",sl.min(),flush=True)
    if de<1e-8 and sl.min()>-1e-7: break
```
