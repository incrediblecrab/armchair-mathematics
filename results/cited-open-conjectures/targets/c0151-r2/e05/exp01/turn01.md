```python
import os, tempfile, importlib.util
os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["OMP_NUM_THREADS"] = "1"
from pathlib import Path
import numpy as np
import networkx as nx
from itertools import permutations, product, combinations
from math import gcd
from functools import reduce
from scipy.optimize import linprog

work = Path(tempfile.mkdtemp(prefix="k5-edge-flag-"))
print("Workspace:", work, flush=True)
print("SDP packages:", {p: bool(importlib.util.find_spec(p)) for p in ("cvxpy","clarabel","scs","cvxopt")})
atlas = nx.graph_atlas_g()
graphs = [g for g in atlas if len(g)==6 and max(map(len,nx.find_cliques(g)))<=4]
P = np.array(list(permutations(range(6))))
X = np.array([nx.to_numpy_array(g,dtype=np.int8)[P[:,:,None],P[:,None,:]] for g in graphs])
H = len(X)
def mask(X,ids):
    return sum((1<<k)*X[...,i,j].astype(np.int32) for k,(i,j) in enumerate(combinations(ids,2)))
def canonical_table(n):
    ps = np.array(list(permutations(range(n))))
    table = []
    for m in range(1<<(n*(n-1)//2)):
        a = np.zeros((n,n),dtype=np.int8)
        for k,(i,j) in enumerate(combinations(range(n),2)):
            a[i,j]=a[j,i]=(m>>k)&1
        table.append(mask(a[ps[:,:,None],ps[:,None,:]],range(n)).min())
    return np.array(table)
def colors_for(n,m):
    for c in product(range(4), repeat=n):
        if all((c[i]!=c[j])==bool(m>>k&1) for k,(i,j) in enumerate(combinations(range(n),2))):
            return c
    return None
def flag(a,roots,ext):
    if not roots:
        return sum(a[...,i,j].astype(np.int32) for i,j in combinations(ext,2))
    def pat(i):
        return sum((1<<k)*a[...,r,i].astype(np.int32) for k,r in enumerate(roots))
    if len(ext)==1:
        return pat(ext[0])
    x,y=map(pat,ext)
    return 2*((1<<len(roots))*np.minimum(x,y)+np.maximum(x,y))+a[...,ext[0],ext[1]]
D = {}
blocks=[]
def make_blocks(r,l,weight,name):
    roots = list(range(r))
    e1=list(range(r,r+l)); e2=list(range(r+l,r+2*l))
    rm = mask(X,roots) if r>=2 else np.zeros((H,720),dtype=np.int32)
    ms = np.unique(canonical_table(r)) if r else [0]
    f1=flag(X,roots,e1); f2=flag(X,roots,e2)
    for m in ms:
        ok=(rm==m)
        if not ok.any(): continue
        vals=np.unique(f1[ok])
        lookup=np.zeros(max(f1.max(),f2.max())+1,dtype=int)
        lookup[vals]=np.arange(len(vals))
        ix=lookup[f1]*len(vals)+lookup[f2]
        raw=np.array([np.bincount(j[k],weights=w[k],minlength=len(vals)**2).astype(np.int64)
                      for j,k,w in zip(ix,ok,weight)]).reshape(H,len(vals),len(vals))
        colors=colors_for(r,m)
        basis=np.eye(len(vals),dtype=np.int64)
        if colors is not None:
            counts=np.zeros(len(vals),dtype=int)
            for extcolors in product(range(4),repeat=l):
                c=np.array(colors+extcolors)
                z=flag(c[:,None]!=c[None,:],roots,e1)
                counts[np.where(vals==z)[0][0]]+=1
            j=int(np.argmax(counts))
            keep=[i for i in range(len(vals)) if i!=j]
            basis=basis[:,keep]*counts[j]
            basis[j,:]=-counts[keep]
            for i in range(basis.shape[1]):
                basis[:,i]//=reduce(gcd,map(int,abs(basis[:,i])))
        if not basis.shape[1]: continue
        G=basis.T@raw@basis
        assert np.array_equal(G,G.transpose(0,2,1))
        key=f"{name}_{m}"
        D["G"+key]=G
        D["B"+key]=basis
        D["F"+key]=vals
        blocks.append(key)
one=np.ones((H,720),dtype=np.int64)
for r,l in [(4,1),(2,2),(0,3)]:
    make_blocks(r,l,one,"r"+str(r))
# (16 delta-9) times nonnegative centered flag squares on four independent draws.
dw=16*X[:,:,4,5].astype(np.int64)-9
for r,l in [(2,1),(0,2)]:
    make_blocks(r,l,dw,"density_r"+str(r))

c4=canonical_table(4)[mask(X,[0,1,2,3])]
lin=[]; names=[]
for m in np.unique(c4):
    event=(c4==m)
    if colors_for(4,int(m)) is None:
        lin.append((dw*event).sum(1)); names.append("lower_"+str(m))
    lin.append(((3-4*X[:,:,4,5])*event).sum(1)); names.append("upper_"+str(m))
for e in [0,1]:
    lin.append(((16*X[:,:,0,1].astype(np.int64)-9)*(3-4*X[:,:,2,3])*(X[:,:,4,5]==e)).sum(1))
    names.append("both_"+str(e))
L=np.array(lin).T
bad=np.array([any(g.subgraph(t).number_of_edges()==1 for t in combinations(g,3)) for g in graphs])
# Integer indices for the two kernels and the shared xy pair in the six-draw expansion.
def ix(i,j):
    p=2*X[:,:,i,4]+X[:,:,j,4]
    q=2*X[:,:,i,5]+X[:,:,j,5]
    return 4*p+q
I=ix(0,1); J=ix(2,3)
E=X[:,:,0,1]*X[:,:,2,3]; A=X[:,:,4,5]
D.update(blocks=blocks,L=L,lnames=names,bad=bad,I=I,J=J,E=E,A=A,
         masks=mask(X[:,0],range(6)))
np.savez_compressed(work/"data.npz",**D)
print("Six-vertex classes:",H,"non-multipartite:",bad.sum(),"Gram dimensions:",
      [(k,D["G"+k].shape[1]) for k in blocks],flush=True)

# Initial LP cone: integer rank-one forms. Every target and generator is exact;
# the floating LP here is only for discovering a certificate.
cols=[v for v in L.T]
for k in blocks:
    G=D["G"+k]
    for i in range(G.shape[1]):
        cols.append(G[:,i,i])
        for j in range(i):
            for s in (-1,1):
                cols.append(G[:,i,i]+G[:,j,j]+2*s*G[:,i,j])
C=np.array(cols,dtype=float).T
C=np.unique(C[:,np.any(C!=0,axis=0)],axis=1)
C/=np.max(np.abs(C),axis=0)
M=np.column_stack([C,bad])
obj=np.r_[np.zeros(C.shape[1]),-1.]
u=np.array([0,1,-1,0]); v=np.array([0,1,1,-1]); w=np.array([1,0,0,0])
for b8,c in [(3,1),(2,1),(4,1),(3,0),(2,2),(4,2),(0,0),(6,1)]:
    # K=N/8, b=b8/8, a=3/2-2b, and v+c*w is the symmetric direction.
    z=v+c*w
    N=(12-2*b8)*np.outer(u,u)+b8*np.outer(z,z)
    nf=N.ravel()
    target=(E*(36-(8*A.astype(np.int64)+nf[I])*(8*A.astype(np.int64)+nf[J]))).sum(1)
    res=linprog(obj,A_ub=M,b_ub=target/64.,bounds=[(0,None)]*C.shape[1]+[(None,None)],method="highs")
    print("b,c =",str(b8)+"/8",c,"LP off-multipartite margin /720:",
          res.fun/(-720) if res.success else res.message,flush=True)
```
