```python
from itertools import product, combinations_with_replacement
from functools import lru_cache
from math import comb
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix, vstack

# Width 7, negative branch, with an all-plus row on H (|H|=7).
# Every negative pair meets H. There must be a crossing pair xy, x in H,
# y outside: at most 21 pairs lie inside. Pin one maximizing the number
# a of its five pluses in H. Condition on ALL sites of both pinned rows.
# The residual packing has at most one minus per row, so its possible
# profiles can be enumerated exactly, independent of the original arity.
@lru_cache(None)
def C(n,k):
    return comb(int(n),int(k)) if 0 <= k <= n else 0

def split(k,G):
    if len(G)==1:
        if k<=G[0]: yield (k,)
        return
    for i in range(min(k,G[0])+1):
        for v in split(k-i,G[1:]): yield (i,)+v

# List attainable multisets of residual singleton-row positive widths.
# Each pair of rows requires one of their two sites to mark the other.
# Assigning each pair to an endpoint with capacity p_i is feasible iff
# every k sites have total capacity >= choose(k,2), by Hall's theorem.
# A residual pure row of width p0 additionally forces count <= p0.
sp=[]
for k in range(12):
    for v in combinations_with_replacement(range(6),k):
        if all(sum(v[:j])>=C(j,2) for j in range(2,k+1)):
            sp.append([v.count(i) for i in range(6)])
SP=np.array(sp,dtype=int)
S=SP.sum(axis=1)
rng=np.random.default_rng(51559)
# Integer support directions; all cuts checked against enumerated profiles.
dirs={(1,)*6}
for k in range(1,7):
    for v in combinations_with_replacement(range(6),k):
        if len(set(v))==k: dirs.add(tuple(int(i in v) for i in range(6)))
for _ in range(220):
    v=sorted(rng.integers(0,20,size=6).tolist(),reverse=True)
    if v[0]: dirs.add(tuple(v))
for j in range(1,12):
    for w in range(1,8):
        dirs.add(tuple(max(0,j-w*i) for i in range(6)))
D=np.array(sorted(dirs),int)
h=SP@D.T
H=np.array([h[S<=k].max(axis=0) for k in range(12)])
# For any direction d, d·counts + sum (H[11]-H[pure width])*pureCounts <= H[11].
# Include the pure-row multiplicity bound separately.
normals=np.column_stack([D,(H[11]-H[:8]).T])
normals=np.vstack([normals,[0]*6+[1]*8])
rhs=np.r_[H[11],1]
del h

def problem(a,n=32):
    # Five pinned groups, then residual sites. A sufficiently large n
    # works for all configurations that compress to <=n (indeed 32 here).
    G=(1,a,6-a,1,5-a,n-13+a)
    pp=(0,a,0,0,5-a,0); mm=(1,0,0,1,0,0)
    pure=((1,a,6-a,0,0,0),(0,)*6)
    ts=[]
    for r in (1,2):
        for M in split(r,G):
            if not sum(M[:3]): continue
            for P in split(7-r,tuple(g-m for g,m in zip(G,M))):
                pinned=(P==pp and M==mm)
                if r==2 and sum(M[:3])==1 and sum(P[:3])>a: continue
                if not pinned and not(P[0]+P[3]+M[1]+M[4]): continue
                ts.append((P,M,r,pinned))
    ts.append((*pure,0,True))
    V=len(ts)
    keys=list(product(*(range(g+1) for g in G[:-1])))
    # For each assignment orbit, project to the residual pure/single
    # counts. Use integer layer multiplicities, not probabilities.
    def prod(v):
        k=1
        for z in v:k*=z
        return k
    cards=np.array([prod(C(g,k) for g,k in zip(G,U)) for U in keys])
    tr=[]
    for U in keys:
        ii=[];jj=[];dd=[]
        for j,(P,M,_,_) in enumerate(ts):
            m=prod(C(g-p-b,k-b) for g,p,b,k in zip(G[:-1],P,M,U))
            if m:
                assert M[-1] in (0,1)
                ii.append(P[-1]+(0 if M[-1] else 6))
                jj.append(j);dd.append(m)
        tr.append(csr_matrix((dd,(ii,jj)),shape=(14,V),dtype=np.int64))
    by_r=np.array([r for _,_,r,_ in ts])
    unit=np.array([int(t[3]) for t in ts])
    bds=[(1,1) if p else (0,None) for p in unit]
    # Distinct internal negative masks, also distinct minus sites for
    # singleton rows. Only the six unpinned-block counts enter here.
    neg=sorted(set(M for P,M,r,p in ts if r))
    A=[];B=[]
    for m in neg:
        A.append(csr_matrix([[int(t[1]==m) for t in ts]]))
        B.append(prod(C(g,k) for g,k in zip(G,m)))
    return V,tr,cards,by_r,bds,A,B

def run(a):
    V,tr,cards,r,bds,base,baseb=problem(a)
    A=base[:];B=baseb[:]
    seen=set()
    for q1 in [0,1]:
        eq=csr_matrix([(r==1).astype(int)])
        obj=(r==2).astype(int)
        need=50-2*q1
        for it in range(45):
            X=vstack(A).tocsr()
            scale=np.maximum(1,np.array(B))
            res=linprog(-obj,A_ub=X.multiply((1/scale)[:,None]),
                b_ub=np.array(B)/scale,A_eq=eq,b_eq=[q1],bounds=bds,method="highs")
            if not res.success:
                print("a",a,"q1",q1,"solver",res.message,flush=True)
                break
            if -res.fun<need-1e-6:
                # Exact integral dual bound: fix pins; all unpinned
                # candidate multiplicities together sum to at most 128.
                L=10**10
                y=np.maximum(0,np.rint(-L*res.ineqlin.marginals/scale)).astype(np.int64)
                z=round(-L*res.eqlin.marginals[0])
                ids=np.flatnonzero(y)
                T=X[ids].T.tocsr()
                if len(ids) and int(abs(T).sum(axis=1).max())*int(y.max())>=2**62:
                    coeff=np.array(T.toarray(),dtype=object)@y[ids].astype(object)
                else:coeff=T@y[ids]
                delta=[L*int(o)-int(c)-z*int(i) for o,c,i in zip(obj,coeff,r==1)]
                value=sum(int(yy)*int(b) for yy,b in zip(y,B))+z*q1
                value+=sum(d for d,bd in zip(delta,bds) if bd==(1,1))
                value+=128*max([0]+[d for d,bd in zip(delta,bds) if bd!=(1,1)])
                print("a",a,"q1",q1,"target",need,"integer upper",value//L,
                      "cuts",len(seen),"exact exclusion",value<need*L,flush=True)
                break
            bad=[]
            for j,T in enumerate(tr):
                p=T@res.x/cards[j]
                slack=(normals@p-rhs)/np.maximum(1,rhs)
                for k in np.argsort(slack)[-3:]:
                    if slack[k]>1e-7 and (j,k) not in seen:
                        bad.append((slack[k],j,int(k)))
            if not bad or it==44:
                print("a",a,"q1",q1,"target",need,"relaxation upper",round(-res.fun,6),
                      "iterations",it+1,"unadded cuts",len(bad),flush=True)
                break
            for _,j,k in sorted(bad,reverse=True)[:110]:
                A.append(csr_matrix(normals[k:k+1])@tr[j])
                B.append(int(cards[j])*int(rhs[k]))
                seen.add((j,k))

print("residual singleton profiles",len(SP),"directions",len(normals),flush=True)
for a in [0,5,1,4,2,3]: run(a)
```
