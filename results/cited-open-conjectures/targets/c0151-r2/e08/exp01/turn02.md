```python
import itertools as it
import importlib.util
import tempfile
from pathlib import Path
from fractions import Fraction
import numpy as np
import networkx as nx

print("solver availability:", {p: bool(importlib.util.find_spec(p))
      for p in ("cvxpy", "clarabel", "scs", "cvxopt", "highspy")})
atlas = nx.graph_atlas_g()
def adj(g):
    return nx.to_numpy_array(g, nodelist=sorted(g), dtype=np.int64)
def mask(X, k):
    out = np.zeros(X.shape[:-2], dtype=np.int64)
    for i, (a,b) in enumerate(it.combinations(range(k), 2)):
        out += X[...,a,b] << i
    return out
def multipartite(X):
    return not any(X[i,j]+X[i,k]+X[j,k] == 1
                   for i,j,k in it.combinations(range(len(X)),3))
def k5free(X):
    return not any(all(X[i,j] for i,j in it.combinations(S,2))
                   for S in it.combinations(range(len(X)),5))

# Independent direct check on all eligible graph-atlas graphs.
best = None
nt = nf = neq = 0
for g in atlas[1:]:
    A = adj(g)
    n = len(A)
    if 16*int(A.sum()) < 9*n*n or not k5free(A):
        continue
    B = 1-A
    d = B.sum(1)
    h = B@d
    b1,b2,b3,b4 = map(int,(d.sum(),d@d,d@h,h@h))
    Bsq = B@B
    t3,t4 = map(int,((Bsq*B).sum(),(Bsq*Bsq).sum()))
    q = (16*(n*n-b1)*n**4-9*n**6
         -128*(t3*n**3-2*b3*n*n+b1*b2*n)
         +256*(t4*n*n-2*b4*n+b2*b2))
    nt += 1
    nf += q>0
    neq += q==0
    if q!=0:
        item = Fraction(q,16*n**6),n,int(mask(A,n))
        if best is None or item>best:
            best=item
print("atlas eligible, failures, equalities, best nontie:",nt,nf,neq,best)

graphs = [adj(g) for g in atlas if len(g)==6 and k5free(adj(g))]
pp = np.array(list(it.permutations(range(6))))
# All integer coefficient tables below have common denominator 16*6!.
den = 16*len(pp)
N = len(graphs)
data = dict(den=den, masks=np.array([mask(x,6) for x in graphs]),
            multi=np.array([multipartite(x) for x in graphs],dtype=int))
T = np.zeros(N,dtype=np.int64)
roots = {0:[np.zeros((0,0),dtype=int)]}
for l in (2,4):
    roots[l]=[adj(g) for g in atlas if len(g)==l]

def flags(X,l,k,start):
    if l==0:
        return sum(X[:,i,j] for i,j in it.combinations(range(start,start+k),2))
    def code(v):
        return sum(X[:,i,v]<<i for i in range(l))
    a=code(start)
    if k==1:
        return a
    b=code(start+1)
    hi,lo=np.maximum(a,b),np.minimum(a,b)
    return 2*(hi*(hi+1)//2+lo)+X[:,start,start+1]

blocks=[]
for weighted,l,k,dim in [(0,0,3,4),(0,2,2,20),(0,4,1,16),
                          (1,0,2,2),(1,2,1,4)]:
    for H in roots[l]:
        hm=int(mask(H,l))
        orbit=len({int(mask(H[np.ix_(p,p)],l)) for p in it.permutations(range(l))})
        v=np.zeros(dim,dtype=np.int64)
        if multipartite(H):
            rootcols=[]
            for j in range(l):
                rootcols.append(next((rootcols[i] for i in range(j) if not H[i,j]),
                                     len(set(rootcols))))
            colors=np.array([tuple(rootcols)+c for c in it.product(range(4),repeat=k)])
            np.add.at(v,flags((colors[:,:,None]!=colors[:,None,:]).astype(int),l,k,l),1)
        idx=len(blocks)
        blocks.append((weighted,l,k,dim,hm,orbit))
        data["v%d"%idx]=v
        data["C%d"%idx]=np.zeros((N,dim,dim),dtype=np.int32)

nonmulti4=[H for H in roots[4] if not multipartite(H)]
L=np.zeros((N,len(nonmulti4)),dtype=np.int32)
for gi,A in enumerate(graphs):
    X=A[pp[:,:,None],pp[:,None,:]]
    B=1-X
    e01=B[:,0,1]
    p2=e01*B[:,1,2]
    p3=p2*B[:,2,3]
    p4=p3*B[:,3,4]
    t3=p2*B[:,2,0]
    t4=p3*B[:,3,0]
    T[gi]=np.sum(9-16*X[:,0,1]+128*(t3-2*p3+e01*B[:,2,3]*B[:,3,4])
                 -256*(t4-2*p4+p2*B[:,3,4]*B[:,4,5]))
    ms={l:mask(X,l) for l in roots}
    dw=16*X[:,4,5]-9
    for j,H in enumerate(nonmulti4):
        L[gi,j]=dw[ms[4]==int(mask(H,4))].sum()
    for i,(weighted,l,k,dim,hm,orbit) in enumerate(blocks):
        ok=ms[l]==hm
        a,b=flags(X,l,k,l)[ok],flags(X,l,k,l+k)[ok]
        C=data["C%d"%i][gi]
        np.add.at(C,(a,b),orbit*(dw[ok] if weighted else 16))
        assert np.array_equal(C,C.T)

data.update(T=T,L=L,blocks=np.array(blocks,dtype=int),
            Lroot=np.array([mask(H,4) for H in nonmulti4]))
# Independent identity check: average the six-mask target over all ordered
# draws from the balanced four-type template, allowing arbitrary collisions.
m_to_t={}
for A,t in zip(graphs,T):
    for m in set(mask(A[pp[:,:,None],pp[:,None,:]],6).tolist()):
        m_to_t[m]=int(t)
c=np.array(list(it.product(range(4),repeat=6)))
m=mask((c[:,:,None]!=c[:,None,:]).astype(int),6)
assert sum(m_to_t[i] for i in m)==0
work=Path(tempfile.mkdtemp(prefix="pm2_flags_",dir="."))
np.savez_compressed(work/"tables.npz",**data)
print("table:",str(work/"tables.npz"),"denominator",den,"classes",N,
      "labeled masks",len(m_to_t),"multipartite classes",sum(data["multi"]))
print("raw target numerator: minimum, negative classes, maximum:",
      min(T),sum(T<0),max(T),"blocks",len(blocks),"density multipliers",L.shape[1])
```
