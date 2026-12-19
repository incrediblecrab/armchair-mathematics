```python
import os
for k in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"):
    os.environ[k]="1"
import itertools as it, math, shutil, subprocess, tempfile, time
from pathlib import Path
from importlib.util import find_spec
import numpy as np
from scipy import sparse
from scipy.optimize import linprog

print("SDP tools:", {s:bool(find_spec(s)) for s in
      ("cvxpy","cvxopt","clarabel","scs","mosek","numba","pynauty")}, flush=True)
if find_spec("cvxpy"):
    import cvxpy as cp
    print("solvers:",cp.installed_solvers(),flush=True)
work=Path("k5trace8_cache")
work.mkdir(exist_ok=True)
start=time.monotonic()

def bit(i,j):
    i,j=sorted((i,j))
    return 1<<(j*(j-1)//2+i)

# Enumerate by vertex extension. Canonicalize by stable color refinement,
# minimizing the mask over permutations within final color classes.
cpp=r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <set>
#include <vector>
using namespace std;
using U=uint32_t;
U bit(int i,int j){if(i>j)swap(i,j);return 1u<<(j*(j-1)/2+i);}
int n, col[8], p[8]; U adj[8],best;
void canon(int k,U used,U z){
    if(k==n){best=min(best,z);return;}
    U tried=0;
    for(int u=0;u<n;u++)if(!(used>>u&1)&&col[u]==col[p[k]]){
        bool skip=false;
        for(int v=0;v<u;v++)if((tried>>v&1)&&
           !((adj[u]^adj[v])&~((1u<<v)|(1u<<u))))skip=true;
        if(skip)continue;
        tried|=1u<<u;
        U a=z;
        for(int j=0;j<k;j++)if(adj[u]>>p[j]&1)a|=bit(j,k);
        if(a>=best)continue;
        int pos=k;while(p[pos]!=u)pos++;
        swap(p[pos],p[k]);canon(k+1,used|(1u<<u),a);swap(p[pos],p[k]);
    }
}
U key(U x){
    fill(adj,adj+8,0);fill(col,col+8,0);
    for(int j=0;j<n;j++)for(int i=0;i<j;i++)if(x&bit(i,j)){
        adj[i]|=1u<<j;adj[j]|=1u<<i;}
    for(;;){
        uint64_t sig[8],s[8];
        for(int i=0;i<n;i++){
            sig[i]=uint64_t(col[i])<<40;
            for(int j=0;j<n;j++)if(adj[i]>>j&1)sig[i]+=1ull<<(4*col[j]);
            s[i]=sig[i];}
        sort(s,s+n);int m=unique(s,s+n)-s;bool same=true;
        for(int i=0;i<n;i++){
            int t=lower_bound(s,s+m,sig[i])-s;
            if(t!=col[i])same=false;col[i]=t;}
        if(same)break;
    }
    for(int i=0;i<n;i++)p[i]=i;
    sort(p,p+n,[](int a,int b){return col[a]<col[b];});
    best=~0u;canon(0,0,0);return best;
}
int main(){
    set<U> cur{0};
    for(n=2;n<=8;n++){
        set<U> next;
        for(U x:cur){
            vector<int> cl;
            for(int a=0;a<n-1;a++)for(int b=0;b<a;b++)for(int c=0;c<b;c++)
             for(int d=0;d<c;d++){
                U e=bit(a,b)|bit(a,c)|bit(a,d)|bit(b,c)|bit(b,d)|bit(c,d);
                if((x&e)==e)cl.push_back((1<<a)|(1<<b)|(1<<c)|(1<<d));}
            for(int v=0;v<1<<(n-1);v++){
                bool ok=true;for(int f:cl)if((v&f)==f)ok=false;
                if(ok)next.insert(key(x|(U(v)<<((n-1)*(n-2)/2))));}}
        cur.swap(next);
    }
    for(U x:cur)printf("%u\n",x);
}'''
cc=next((x for x in ("c++","g++","clang++") if shutil.which(x)),None)
assert cc,"C++ compiler unavailable"
with tempfile.TemporaryDirectory() as td:
    exe=str(Path(td)/"enumerate")
    subprocess.run([cc,"-std=c++14","-O3","-x","c++","-","-o",exe],
                   input=cpp.encode(),check=True)
    H=np.array(subprocess.check_output([exe]).split(),dtype=np.uint32)
V=tuple(range(8)); N=len(H)
print("unlabeled K5-free graphs:",N,"elapsed",time.monotonic()-start,flush=True)

def ind(m,v):
    z=np.zeros_like(m)
    for j in range(len(v)):
        for i in range(j):
            a=bit(v[i],v[j]); b=bit(i,j)
            z|=((m&a)!=0).astype(m.dtype)*b
    return z

def canon_table(k,r):
    m=np.arange(1<<math.comb(k,2),dtype=np.uint32)
    return np.minimum.reduce([ind(m,tuple(range(r))+q)
            for q in it.permutations(range(r,k))])

tables=[]; flags=[]; vs=[]
for k,r,edge in ((4,0,None),(5,2,0),(5,2,1)):
    t=canon_table(k,r)
    masks=sorted({int(x) for x in t if edge is None or
                  (x&1==edge and x!=1023)})
    tab=np.full(len(t),-1,dtype=np.int32)
    for j,x in enumerate(masks):tab[t==x]=j
    roots=() if r==0 else ((0,0) if edge==0 else (0,1))
    v=np.zeros(len(masks),dtype=int)
    for pr in it.product(range(4),repeat=k-r):
        colors=roots+pr
        z=sum(bit(i,j) for j in range(k) for i in range(j) if colors[i]!=colors[j])
        v[tab[z]]+=1
    flags.append(np.array(masks));vs.append(v);tables.append(tab)
R=[len(s) for s in flags]
offset=np.cumsum([0]+[r*r for r in R])
print("flag orders",R,"kernel supports",[np.count_nonzero(v) for v in vs],flush=True)

# C/den are the order-eight injective cycle densities, including one edge.
C=np.zeros((N,7),dtype=np.int16);den=[]
for k in range(2,9):
    cycles=set()
    for q in it.permutations(V,k):
        if q[0]!=min(q) or k>2 and q[1]>q[-1]:continue
        cycles.add(sum({bit(q[i-1],q[i]) for i in range(k)}))
    den.append(len(cycles))
    for mask in cycles:C[:,k-2]+=(H&mask)==mask
den=np.array(den)
assert np.all(den==[28,56,210,672,1680,2880,2520])

# One sparse matrix for all three flag products. Gamma = F vec(Q)/1120;
# vec uses upper-triangle entries at standard row-major positions.
codes=[]
for q in it.combinations(V,4):
    a=tables[0][ind(H,q)];b=tables[0][ind(H,tuple(i for i in V if i not in q))]
    codes.append((np.minimum(a,b)*R[0]+np.maximum(a,b)).astype(np.uint16))
for x,y in it.permutations(V,2):
    rem=tuple(i for i in V if i not in (x,y))
    subs=list(it.combinations(rem,3))
    inds=[]
    isedge=(H&bit(x,y))!=0
    for q in subs:
        m=ind(H,(x,y)+q)
        inds.append(np.where(isedge,tables[2][m],tables[1][m]))
    for j,q in enumerate(subs):
        a,b=inds[j],inds[-1-j]
        assert set(q).isdisjoint(subs[-1-j])
        codes.append((np.where(isedge,offset[2],offset[1])+
            np.minimum(a,b)*np.where(isedge,R[2],R[1])+np.maximum(a,b)).astype(np.uint16))
assert offset[-1]<65536 and len(codes)==1190
codes=np.array(codes,dtype=np.uint16)
parts=[]
for lo in range(0,N,200):
    m=codes[:,lo:lo+200].T.copy();n=len(m)
    w=np.ones(m.shape,dtype=np.int16);w[:,:70]=16
    f=sparse.csr_matrix((w.ravel(),m.ravel().astype(np.int32),
         np.arange(n+1,dtype=np.int32)*1190),shape=(n,offset[-1]))
    f.sum_duplicates()
    parts.append(f)
F=sparse.vstack(parts,format="csr");del codes,parts
assert np.all(np.asarray(F.sum(axis=1)).ravel()==2240)
eq=np.array([all((bool(z&bit(i,j))+bool(z&bit(i,k))+bool(z&bit(j,k)))!=1
        for i,j,k in it.combinations(V,3)) for z in H])
print("sparse entries",F.nnz,"forced equalities",eq.sum(),flush=True)
sparse.save_npz(work/"F.npz",F)
np.savez(work/"data.npz",H=H,C=C,den=den,eq=eq,R=R,**{
    **{"flags"+str(i):flags[i] for i in range(3)},**{"v"+str(i):vs[i] for i in range(3)}})

# Initial joint LP over h and adaptively priced rationalizable Gram directions.
# Negative eigenvalues in the LP dual supply the next flag-square columns.
M=np.zeros((N,9))
M[:,2:]=C/den*4.**np.arange(2,9)
A=np.stack([M[:,j+5]-M[:,j+4]-5*M[:,j+3]-3*M[:,j+2] for j in range(4)],1)
b=9-(M[:,4]+2*M[:,3]+M[:,2])/16
x=np.arange(-32,48)/16
grid=(3-x[:,None])*x[:,None]**np.arange(4)
rhs=np.full(len(x),1/16.)
rhs[x>=0]-=1/(1+x[x>=0])**2
grid=np.vstack([grid,[1,3,9,27]]);rhs=np.r_[rhs,-1/32]
K=[np.eye(r)-np.outer(v,v)/(v@v) for r,v in zip(R,vs)]
Y=[[] for _ in R];cols=[]
Fc=F.astype(float)
for t in range(35):
    D=np.column_stack([A,-np.ones(N),*cols])
    G=np.vstack([D,np.pad(grid,((0,0),(0,D.shape[1]-4)))])
    s=linprog(np.r_[[0]*4,1,np.zeros(len(cols))],A_ub=G,b_ub=np.r_[b,rhs],
              bounds=[(None,None)]*5+[(0,None)]*len(cols),method="highs-ds")
    assert s.success,s.message
    print("pricing",t,"excess bound",s.fun,"squares",len(cols),flush=True)
    if s.fun<1e-8 or time.monotonic()-start>228:break
    z=Fc.T@(-s.ineqlin.marginals[:N])/1120
    new=[]
    for j,r in enumerate(R):
        mat=z[offset[j]:offset[j+1]].reshape(r,r)
        mat=(mat+mat.T)/2
        e,L=np.linalg.eigh(K[j]@mat@K[j])
        for h in np.where(e < -1e-8)[0][:6]:
            u=L[:,h]/np.max(abs(L[:,h]))
            new.append((j,u))
    if not new:break
    for j,u in new:
        Y[j].append(u)
        cols.append(Fc[:,offset[j]:offset[j+1]]@np.outer(u,u).ravel()/1120)
np.savez(work/"pricing.npz",**{"Y"+str(i):np.array(Y[i]) for i in range(3)})
print("cache",work,"elapsed",time.monotonic()-start,flush=True)
```
