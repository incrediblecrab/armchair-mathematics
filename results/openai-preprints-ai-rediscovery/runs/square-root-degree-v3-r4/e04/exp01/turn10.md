```python
# Search dyadic type cycles, allowing a gate to correct its output bias with
# fresh independent dyadic coins. If the core has bias q and target bias t,
# retain the core with probability a and otherwise use an auxiliary output.
# Every dyadic a strictly below min(t/q,(1-t)/(1-q)) can be approached by
# a dyadic realization: choose integers A,B with A*q+B=2^h*t,
# 0<=B<=2^h-A, and use A selector outcomes for the core, B for constant 1.
# Since q is dyadic, requiring A divisible by its denominator suffices.
# These auxiliary leaves add a fixed degree cost per node, not per child.
# On a cycle, a strict product of corrected slopes > sqrt(product of degrees)
# therefore suffices. No interpolation or common potential is presumed here.
import os
os.environ["OPENBLAS_NUM_THREADS"] = "1"
import subprocess, tempfile
from pathlib import Path
import numpy as np

src = r'''
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <vector>
using namespace std;
using U=uint64_t;
struct Group {
 int n,N; U full,c[6]{},sw[5]{};
 Group(int n):n(n),N(1<<n),full(N==64?~U(0):(U(1)<<N)-1) {
   for(int x=0;x<N;x++)for(int i=0;i<n;i++)if(x>>i&1)c[i]|=U(1)<<x;
   for(int i=0;i+1<n;i++)sw[i]=c[i]&~c[i+1];
 }
 vector<U> orbit(U g) const {
   vector<U> a{g}; unordered_set<U> seen{g};
   auto add=[&](U x){if(seen.insert(x).second)a.push_back(x);};
   for(size_t k=0;k<a.size();k++){
     U t=a[k],lo=full^c[0];
     add(t^full);add(((t&lo)<<1)|((t>>1)&lo));
     for(int i=0;i+1<n;i++){int j=1<<i;U z=(t^(t>>j))&sw[i];add(t^z^(z<<j));}
   }
   return a;
 }
 string key(U m) const {
   int a[64];
   for(int x=0;x<N;x++)a[x]=(m>>x)&1;
   for(int k=1;k<N;k*=2)for(int x=0;x<N;x++)if(!(x&k)){
     int u=a[x],v=a[x+k];a[x]=u+v;a[x+k]=u-v;
   }
   string s;for(int x=0;x<N;x++)if(__builtin_popcount(x)==3)s+=char(a[x]);
   return s;
 }
};
int main(){
 vector<U> G{0,1};
 for(int n=1;n<6;n++){
   Group A(n),B(n+1); unordered_map<string,vector<U>> bins;
   for(U g:G)for(U h:A.orbit(g))bins[A.key(h)].push_back(h);
   unordered_set<U> cand;
   for(U g:G)for(U h:bins[A.key(g)])cand.insert(g|(h<<(1<<n)));
   G.clear();
   while(!cand.empty()){
     auto a=B.orbit(*cand.begin());
     G.push_back(*min_element(a.begin(),a.end()));
     for(U h:a)cand.erase(h);
   }
 }
 sort(G.begin(),G.end());for(U g:G)cout<<g<<"\n";
}
'''
with tempfile.TemporaryDirectory() as td:
    p=Path(td)
    (p/"cat.cpp").write_text(src)
    subprocess.run(["c++","-O3","-std=c++17",str(p/"cat.cpp"),"-o",str(p/"cat")],check=True)
    G=list(map(int,subprocess.check_output([str(p/"cat")]).split()))
assert len(G)==578
# Include all four-input gates of degree four as well.
G += [int(m)*0x1000100010001 for m in range(65536)
      if (m&0x9669).bit_count() != (m&0x6996).bit_count()]
# Cheap deduplication for the quartics: iterate centered four-bit gates up
# to input permutation and output sign, not all 64 centers of all 65k masks.
from itertools import permutations
def quartics():
    perms=[]
    for p in permutations(range(4)):
        perms.append([sum(((x>>i)&1)<<p[i] for i in range(4)) for x in range(16)])
    rem={m for m in range(65536) if (m&0x9669).bit_count()!=(m&0x6996).bit_count()}
    while rem:
        m=min(rem)
        yield m
        for seq in perms:
            mm=sum(((m>>x)&1)<<i for i,x in enumerate(seq))
            rem.discard(mm); rem.discard(65535^mm)

x=np.arange(64)
wt=np.array([i.bit_count() for i in range(64)])
wal=np.array([[(-1)**((i&j).bit_count()) for i in range(64)] for j in range(64)])
Q=[]; H=[]; deg=[]; labels=[]
def add(mask,centers):
    f=np.array([(mask>>i)&1 for i in range(64)],dtype=np.int16)
    d=max(wt[wal@f!=0],default=0)
    if d<2: return
    vals=f[np.bitwise_xor.outer(centers,x)]
    Q.append(np.stack([vals[:,wt==k].sum(1) for k in range(7)],axis=-1))
    v=[]
    for i in range(6):
        a=x[(x&(1<<i))==0]
        delta=vals[:,a^(1<<i)]-vals[:,a]
        v.append(np.stack([delta[:,wt[a]==k].sum(1) for k in range(6)],axis=-1))
    H.append(np.stack(v,axis=1))
    deg.extend([d]*len(centers))
    labels.extend((mask,int(c)) for c in centers)
for m in G[:578]:
    add(m,x)
for m in quartics():
    add(m*0x1000100010001,[0])
Q=np.concatenate(Q).astype(float)
H=np.concatenate(H).astype(float)
deg=np.array(deg)
norm=np.sqrt(deg)
print("centered cores, including orbit duplicates",len(Q),flush=True)

D=256
P=np.arange(1,D//2+1)/D
N=len(P)
E=np.zeros((N,N)); origin=np.zeros((N,N),dtype=int)
for k,p in enumerate(P):
    q=Q@(p**np.arange(7)*(1-p)**np.arange(6,-1,-1))
    q=np.minimum(q,1-q)
    s=np.abs(H@(p**np.arange(6)*(1-p)**np.arange(5,-1,-1))).sum(1)/norm
    sel=np.argsort(q); qq=q[sel]; ss=s[sel]
    # q<=target: best (1-t)*s/(1-q); q>=target: best t*s/q.
    L=ss/(1-qq); R=ss/np.maximum(qq,1e-300)
    ai=np.maximum.accumulate(np.where(L>=np.maximum.accumulate(L),np.arange(len(L)),0))
    rev=R[::-1]
    bi=len(R)-1-np.maximum.accumulate(np.where(rev>=np.maximum.accumulate(rev),np.arange(len(R)),0))[::-1]
    a=np.searchsorted(qq,P,side="right")-1
    b=np.searchsorted(qq,P,side="left")
    il=ai[np.maximum(a,0)]; ir=bi[np.minimum(b,len(R)-1)]
    left=np.where(a>=0,(1-P)*L[il],0)
    right=np.where(b<len(R),P*R[ir],0)
    E[k]=np.maximum(left,right)
    origin[k]=sel[np.where(left>=right,il,ir)]

# Karp's maximum cycle mean; extract a candidate cycle from path predecessors.
logE=np.log(E)
dp=np.zeros((N+1,N)); par=np.zeros((N+1,N),dtype=int)
for k in range(1,N+1):
    a=dp[k-1,:,None]+logE
    par[k]=a.argmax(axis=0)
    dp[k]=a.max(axis=0)
karp=np.min((dp[N]-dp[:N])/np.arange(N,0,-1)[:,None],axis=0)
v=int(karp.argmax())
path=[v]
for k in range(N,0,-1):
    v=int(par[k,v]); path.append(v)
path.reverse()
cycles=[]
for b in range(1,len(path)):
    for a in range(b-1,-1,-1):
        if path[a]==path[b]:
            seg=path[a:b]
            score=sum(logE[seg[i-1],seg[i]] for i in range(len(seg)))/len(seg)
            cycles.append((score,seg)); break
score,cy=max(cycles,key=lambda z:z[0])
print("numerical best self-edge",float(E.diagonal().max()),"at numerator",1+int(E.diagonal().argmax()))
print("numerical Karp rate",float(np.exp(karp.max())),"extracted rate",float(np.exp(score)))
from fractions import Fraction as F
prod=F(1)
for u,v in zip(cy,cy[1:]+cy[:1]):
    idx=origin[u,v]; p=F(u+1,D); t=F(v+1,D)
    q=sum(int(z)*p**i*(1-p)**(6-i) for i,z in enumerate(Q[idx]))
    q=min(q,1-q)
    slope=sum(abs(sum(int(z)*p**i*(1-p)**(5-i) for i,z in enumerate(h))) for h in H[idx])
    keep=min(t/q,(1-t)/(1-q))
    edge=(keep*slope)**2/int(deg[idx])
    prod*=edge
    print("edge",p,"->",t,"core",hex(labels[idx][0]),"center",labels[idx][1],
          "q",q,"slope",slope,"degree",deg[idx],"retention supremum",keep)
print("extracted cycle squared product, exact:",prod,"strict win:",prod>1)
```
