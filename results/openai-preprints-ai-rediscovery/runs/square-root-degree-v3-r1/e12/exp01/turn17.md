```python
from itertools import product, combinations_with_replacement
from functools import lru_cache
from math import comb
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix, csr_matrix, hstack, diags

# Width 7, negative branch, no all-plus row and at least one one-minus
# row. Pin that row: x minus, H (six sites) plus. In each section obtained
# by fixing x and H, disjoin on the existence and width h of a pure row.
# Given a pure row, EVERY other minus support meets its h plus sites.
# Fixing these too leaves at most one minus per row, whose feasible
# profiles admit arity-free integer support bounds.
@lru_cache(None)
def C(n,k):
    return comb(n,k) if 0<=k<=n else 0

def singles_cuts():
    # A pure row can have positive width 0..6. There are at most 13
    # singleton rows (max positive width 6). Any j singleton rows spend
    # at least choose(j,2) plus marks on each other's distinct sites.
    vec=[]
    for j in range(14):
        for S in combinations_with_replacement(range(7),j):
            if all(sum(S[:k])>=C(k,2) for k in range(2,j+1)):
                vec.append([S.count(i) for i in range(7)])
    V=np.array(vec); sz=V.sum(axis=1)
    rng=np.random.default_rng(8821)
    D={(1,)*7}
    for t in range(7):
        D.add(tuple(int(i<=t) for i in range(7)))
    for t in range(1,14):
        for j in (1,2,3):
            D.add(tuple(max(0,t-j*i) for i in range(7)))
    for _ in range(40):
        D.add(tuple(sorted(rng.integers(0,12,7).tolist(),reverse=True)))
    out=[]
    for d in sorted(D):
        v=V@d; M=int(v.max())
        out.append((d,tuple(M-int(v[sz<=h].max()) for h in range(7)),M))
    out.append(((0,)*7,(1,)*7,1))
    return out
cuts=singles_cuts()

def construct(n):
    L=n-7
    # Root type (pivot bit state +,-,free; number of H plus/minus;
    # outside plus/minus; original minus count).
    root=[]
    for r in (1,2):
        for x in range(3):
            for m in range(r-int(x==1)+1):
                for p in range(7-m):
                    u=7-r-int(x==0)-p; v=r-int(x==1)-m
                    if min(u,v)<0 or u+v>L:continue
                    pin=(x,p,m,u,v)==(1,6,0,0,0)
                    if pin or x==0 or m:
                        root.append((x,p,m,u,v,r))
    V=len(root); nv=V
    ri=[];ci=[];da=[];bs=[];eq=[]
    def con(pairs,b,E=False):
        i=len(bs); bs.append(int(b));eq.append(E)
        for j,c in pairs:
            if c: ri.append(i);ci.append(j);da.append(int(c))
    pin=root.index((1,6,0,0,0,1))
    con([(pin,1)],1,True)
    # Distinct total minus masks, including across rows of the same
    # minus count with different plus patterns.
    for x,m,v in sorted({(x==1,m,v) for x,p,m,u,v,r in root}):
        con([(i,1) for i,(y,p,k,u,l,r) in enumerate(root)
             if (y==1,k,l)==(x,m,v)],C(6,m)*C(L,v))
    singles=len(bs)
    con([(i,1) for i,t in enumerate(root) if t[-1]==1],0,True)
    doubles=len(bs)
    con([(i,1) for i,t in enumerate(root) if t[-1]==2],0,True)
    for X,K in product((0,1),range(7)):
        card=C(6,K)
        M={}
        for i,(x,p,m,u,v,r) in enumerate(root):
            a=C(6-p-m,K-m)*int(x==2 or x==X)
            if a: M.setdefault((u,v),[]).append((i,a))
        pure=sorted(p for p,m in M if not m)
        classes=[-1]+pure
        lam={h:nv+i for i,h in enumerate(classes)};nv+=len(classes)
        con([(j,1) for j in lam.values()],1,True)
        copies={t:[] for t in M}
        for h in classes:
            ell=lam[h]
            if h>=0: copies[h,0].append(ell)
            # If no pure row occurs, a layer bound on the residual
            # packing applies. Otherwise lift each row by the numbers of
            # pluses and minuses on the h designated pure-row sites.
            rows=[]
            for (p,m) in M:
                if not m:continue
                for a in range(min(max(0,h),p)+1):
                    for j in range(min(max(0,h)-a,m)+1):
                        if h>=0 and not j:continue
                        if p+m-a-j>L-max(0,h):continue
                        copies[p,m].append(nv)
                        rows.append((nv,p,m,a,j));nv+=1
            if h<0:
                for k in range(L+1):
                    con([(z,C(L-p-m,k-m)) for z,p,m,_,_ in rows]+
                        [(ell,-C(L,k))],0)
                for d,_,ub in cuts:
                    con([(z,d[p]) for z,p,m,_,_ in rows if m==1]+[(ell,-ub)],0)
            else:
                for k in range(h+1):
                    T=[(z,p-a,m-j,C(h-a-j,k-j)) for z,p,m,a,j in rows]
                    for d,s,ub in cuts:
                        con([(z,c*(s[p] if not m else d[p])) for z,p,m,c in T]+
                            [(ell,(int(k==0)*s[0]-ub)*C(h,k))],0)
                    # Layers on remaining coordinates after this second pin.
                    for k2 in range(L-h+1):
                        con([(z,c*C(L-h-p-m,k2-m)) for z,p,m,c in T]+
                            [(ell,(int(k==0)-1)*C(h,k)*C(L-h,k2))],0)
        for t,terms in M.items():
            con(terms+[(j,-card) for j in copies[t]],0,True)
    X=coo_matrix((np.array(da,dtype=np.int64),(ri,ci)),shape=(len(bs),nv)).tocsr()
    X.eliminate_zeros()
    return X,np.array(bs),np.array(eq),singles,doubles

def run(n,bb):
    A,g,E,s,d=construct(n)
    # Remove identically zero rows; scale once, including right-hand sides.
    g[s]=5;g[d]=53
    scale=np.maximum(1,np.maximum(abs(g),abs(A).max(axis=1).toarray().ravel()))
    H=(diags(1/scale)@A).tocsr()
    from scipy.sparse import vstack
    B=vstack([H[~E],H[E],-H[E]]).tocsr()
    B=hstack([B,-np.ones((B.shape[0],1))]).tocsr()
    print("n",n,"vars",A.shape[1],"rows",A.shape[0],"cuts",len(cuts),flush=True)
    for b in bb:
        g[s]=b;g[d]=53-2*b
        rhs=g/scale
        res=linprog(np.r_[np.zeros(A.shape[1]),1.],A_ub=B,
                    b_ub=np.r_[rhs[~E],rhs[E],-rhs[E]],bounds=(0,None),method="highs")
        if not res.success or res.fun<1e-8:
            print("q1",b,"open",res.message,flush=True)
            continue
        k=(~E).sum();e=E.sum();l=-res.ineqlin.marginals
        y=np.zeros(len(g),dtype=np.int64)
        y[~E]=np.maximum(0,np.rint(1e12*l[:k]/scale[~E])).astype(np.int64)
        y[E]=np.rint(1e12*(l[k:k+e]-l[k+e:])/scale[E]).astype(np.int64)
        ids=np.flatnonzero(y);T=A[ids].T.tocsr()
        if int(abs(T).sum(axis=1).max())*int(max(abs(y)))<2**62:
            c=T@y[ids]
        else:
            c=np.array(T.toarray(),dtype=object)@y[ids].astype(object)
        # 14 sections; allocation variables per section count surviving
        # nonpure rows plus one unit of section probability.
        margin=(128+14*129)*min(0,int(min(c)))-sum(int(g[i])*int(y[i]) for i in ids)
        print("q1",b,"dual rows",len(ids),"integer gap",margin,
              "exact exclusion",margin>0,flush=True)

run(28,[5,4,3,2,1])
```
