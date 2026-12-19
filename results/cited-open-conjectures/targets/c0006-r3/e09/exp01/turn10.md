```python
from collections import Counter
from multiprocessing import get_context
from time import monotonic
import os, shutil, subprocess, tempfile
import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import connected_components

# Can the five avoiding three-letter projections coexist chronologically?
# For a binary shuffle u on X,Y, F_u(r) counts Y's before the r-th X.
# If an SCC of allowed transitions admits ranks 1 <= r[u] <= t with
#   r[v] > F_u(r[u])  for every transition u -> v,
# then a closed walk in it demands a strictly increasing cycle of actual
# occurrence positions. The reversed inequality <= works analogously.
# This certificate uses no conjectural properties of the transition graph.
source = r"""
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <unordered_set>
using namespace std;
int t,n,cnt[3],L[32],R[32],nl,nr,lc[32][3],rc[32][3];
int E[32][32],O[32][32];
long long nodes,leaves,avoiders;
unordered_set<uint64_t> rel;
bool test(int i,int j){
 int a=L[i],b=R[j];
 int e=E[i-1][j],o=O[i][j-1];
 if(abs(a-b)!=2){
   e=max(e,1+O[i][j-1]);
   if(E[i-1][j])o=max(o,1+E[i-1][j]);
 }
 E[i][j]=e;O[i][j]=o;
 // All remaining members of either incident 2t-clique can be appended.
 for(int outside:{0,2}){
   int spent=i+j-lc[i][outside]-rc[j][outside];
   if((a!=outside && o>spent)||(b!=outside && e>spent))return false;
 }
 return true;
}
void rec(int depth){
 nodes++;
 if(depth==n){
   leaves++;
   int w[48],dp[48],u=0,v=0;
   for(int i=0;i<nl;i++)w[i]=L[i+1];
   for(int i=0;i<nr;i++)w[n-1-i]=R[i+1];
   fill(dp,dp+n,1);
   for(int i=n-1;i>=0;i--){
      int l=1;
      for(int j=i+1;j<n;j++)if(abs(w[i]-w[j])!=2){
        int r=dp[j];dp[j]=max(r,l+1);l=max(l,r+1);
      }
      if(l>2*t)return;
   }
   for(int i=0;i<n;i++){
     if(w[i]!=2)u=2*u+(w[i]==1);
     if(w[i]!=0)v=2*v+(w[i]==2);
   }
   avoiders+=2;
   int mask=(1<<(2*t))-1;
   rel.insert((uint64_t(u)<<32)|uint32_t(v));
   rel.insert((uint64_t(mask^v)<<32)|uint32_t(mask^u));
   return;
 }
 bool left=depth%2==0;
 for(int k=0;k<3;k++){
   if(cnt[k]==t || (k==2 && !cnt[0]))continue;
   cnt[k]++;
   bool ok=true;
   if(left){
     ++nl;L[nl]=k;O[nl][0]=1;
     for(int a=0;a<3;a++)lc[nl][a]=lc[nl-1][a]+(a==k);
     for(int j=1;j<=nr;j++)if(!test(nl,j)){ok=false;break;}
   }else{
     ++nr;R[nr]=k;
     for(int a=0;a<3;a++)rc[nr][a]=rc[nr-1][a]+(a==k);
     for(int i=1;i<=nl;i++)if(!test(i,nr)){ok=false;break;}
   }
   if(ok)rec(depth+1);
   if(left)nl--;else nr--;
   cnt[k]--;
 }
}
int main(int argc,char**argv){
 t=atoi(argv[1]);n=3*t;rec(0);
 FILE*f=fopen(argv[2],"wb");assert(f);
 for(auto x:rel){uint32_t uv[2]={uint32_t(x>>32),uint32_t(x)};
                 fwrite(uv,sizeof(uint32_t),2,f);}
 fclose(f);
 printf("t=%d prefix nodes=%lld completed leaves after pruning=%lld "
        "avoiding triples=%lld transitions=%zu\n",t,nodes,leaves,avoiders,rel.size());
 fflush(stdout);
}
"""

def components(m, src, dst, F, t):
    mat = csr_matrix((np.ones(len(src),dtype=np.int8),(src,dst)),shape=(m,m))
    n, lbl = connected_components(mat,directed=True,connection="strong")
    # Ignore arcs outside SCCs: no closed five-walk uses one.
    take = lbl[src]==lbl[dst]
    u,v=src[take],dst[take]
    # Compute least ranks for the forward certificate and greatest ranks
    # for the reverse one, separately by SCC but in one vectorized pass.
    # An out-of-range rank propagates through the entire offending SCC.
    good = []
    for forward in (True,False):
        rank=np.full(m,1 if forward else t,dtype=np.int16)
        while True:
            pre=rank.copy()
            z=F[u%len(F),pre[u]]+int(forward)
            if forward: np.maximum.at(rank,v,z)
            else: np.minimum.at(rank,v,z)
            if np.array_equal(pre,rank): break
        good.append((rank<=t) if forward else (rank>=1))
    valid=good[0]|good[1]
    assert np.all(valid[u]==valid[v])
    cyclic=sorted(set(lbl[u].tolist()))
    unresolved=sorted(set(lbl[u[~valid[u]]].tolist()))
    if unresolved:
        sizes=np.bincount(lbl,minlength=n)
        largest=sorted((int(sizes[c]) for c in unresolved),reverse=True)[:6]
    else: largest=[]
    return len(cyclic),len(unresolved),int((~valid[u]).sum()),largest

def study(arg):
    exe,folder,t,seconds=arg
    path=os.path.join(folder,"rel%d"%t)
    try: subprocess.run([exe,str(t),path],check=True,timeout=seconds)
    except subprocess.TimeoutExpired:
        print("UNKNOWN enumeration cutoff",t,flush=True)
        return
    uv=np.fromfile(path,dtype=np.uint32).reshape(-1,2)
    if t<=6:
        assert len(uv)==[3,17,99,621,4159,28469][t-1]
    raw=np.unique(uv)
    m=len(raw)
    u,v=np.searchsorted(raw,uv).T
    # Sentinel ranks are absorbing for the appropriate propagation.
    F=np.zeros((m,t+2),dtype=np.int16)
    F[:,t+1]=t
    for j,w in enumerate(raw):
        pos=np.flatnonzero([not (int(w)>>(2*t-1-i)&1) for i in range(2*t)])
        F[j,1:t+1]=pos-np.arange(t)
    print("rank certificates without extreme-order filter",t,
          "(cyclic SCCs, unresolved SCCs, unresolved arcs, largest unresolved sizes)",
          components(m,u,v,F,t),flush=True)
    if t==1: return
    types="ABEDC"
    bucket={}
    for p in ("ABDCE","ABDEC"):
        for q in ("DCEAB","DCEBA","DEABC","DEACB","DEBAC","DEBCA","DECAB","DECBA"):
            shape=tuple((p.index(y)<p.index(x),q.index(y)<q.index(x))
                        for x,y in zip(types,types[1:]+types[:1]))
            bucket.setdefault(shape,[]).append((p,q))
    result=Counter();unresolved=[]
    for shape,labels in bucket.items():
        dom=[((raw>>(2*t-1))==f)&((raw&1)==l) for f,l in shape]
        U=[];V=[]
        for i in range(5):
            j=(i+1)%5
            keep=dom[i][u]&dom[j][v]
            U.append(i*m+u[keep]);V.append(j*m+v[keep])
        stats=components(5*m,np.concatenate(U),np.concatenate(V),F,t)
        what="no closed walk" if stats[0]==0 else (
            "chronologically impossible by rank certificate" if stats[1]==0 else "unresolved")
        result[what]+=len(labels)
        if stats[1]: unresolved.append((labels,stats))
    print("admissible first/last orders",t,dict(result),
          "unresolved details",unresolved,flush=True)

if __name__=="__main__":
    with tempfile.TemporaryDirectory() as td:
        exe=os.path.join(td,"wedges")
        subprocess.run([shutil.which("g++") or "clang++","-O3","-std=c++17",
                        "-x","c++","-","-o",exe],input=source,text=True,check=True)
        jobs=[(exe,td,t,sec) for t,sec in
              [(1,5),(2,5),(3,5),(4,8),(5,12),(6,25),(7,85),(8,145)]]
        with get_context("fork").Pool(2) as pool:
            for _ in pool.imap_unordered(study,jobs): pass
```
