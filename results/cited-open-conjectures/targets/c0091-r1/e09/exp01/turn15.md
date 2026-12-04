```python
import itertools as I, time, subprocess, tempfile
from pathlib import Path
import numpy as np
import networkx as nx

start=time.monotonic()
E=list(I.permutations(range(4),2)); P=list(I.permutations(range(4)))
D=np.array([[E.index((p[a],p[b])) for a,b in E] for p in P],np.int32)
rev=np.array([E.index((b,a)) for a,b in E])
norm=np.array([next(d for d in D if d[i]==0) for i in range(12)])
sw=D[P.index((0,1,3,2))]
tri=np.array(list(I.product(range(12),repeat=3)),np.int32); wt=np.array([144,12,1])
act=D[:,tri]@wt; rep=np.unique(act.min(axis=0)); n=len(rep)
orb=np.searchsorted(rep,act.min(axis=0)); canon=(act==rep[orb]).argmax(axis=0)
W=list(I.permutations(range(3))); inv=[W.index(tuple(np.argsort(p))) for p in W]
wire=np.array([tri[:,p]@wt for p in W]);flip=rev[tri]@wt
pw=12**np.arange(4,-1,-1,dtype=np.int32)

def table(g,H):
    idx={v:tuple(i for i in range(6) if H[i]==v) for v in g}
    o=sorted(g,key=lambda v:(-g.degree(v),v));c={};sig=set()
    def dfs(i,k):
        if i==len(o):
            if all(len({c[w] for w in g[v]})==2 for v in g if not idx[v]):
                sig.add(tuple((idx[v],c[v],tuple(sorted({c[w] for w in g[v]}))) for v in g if idx[v]))
            return
        v=o[i]
        for x in range(min(k+1,4)):
            if any(c.get(w)==x for w in g[v]):continue
            c[v]=x;dfs(i+1,max(k,x+1));del c[v]
    dfs(0,0)
    tab=np.zeros(12**5,bool)
    for s in sig:
        opts=[];order=[]
        for inds,x,a in s:
            order.extend(inds)
            opts.append([tuple(E.index((x,y)) for y in z)
                         for z in I.product(set(range(4))-{x},repeat=len(inds))
                         if len(set(a).union(z))==2])
        rows=np.array([sum(q,()) for q in I.product(*opts)],np.int32)
        if not len(rows):continue
        rows=rows[:,np.argsort(order)]
        u=norm[rows[:,0,None],rows][:,1:];tab[u@pw]=1;tab[sw[u]@pw]=1
    tab=tab.reshape((12,)*5);z=np.empty((12,)*6,bool)
    for i,p in enumerate(norm):z[i]=tab[np.ix_(p,p,p,p,p)]
    return z
tiles=[]
def add(g):
    g=nx.convert_node_labels_to_integers(g,ordering="sorted")
    if nx.is_connected(g) and all(1<=d<=3 for _,d in g.degree()) and sum(3-d for _,d in g.degree())==6:
        if not any(len(t)==len(g) and nx.is_isomorphic(t,g) for t in tiles):tiles.append(g)
for g in nx.graph_atlas_g():
    if len(g) in (4,6):add(g)
for g in tiles.copy():
    for v in g:
        if g.degree(v)!=3:continue
        a,b,c=sorted(g[v]);t=g.copy();t.remove_edges_from([(v,b),(v,c)])
        x=len(g);y=x+1;t.add_edges_from([(v,x),(x,y),(y,v),(x,b),(y,c)]);add(t)

desc=[];left=[];packed=[]
for k,g in enumerate(tiles):
    H=tuple(v for v in sorted(g) for _ in range(3-g.degree(v)))
    z=table(g,H); autos=list(nx.isomorphism.GraphMatcher(g,g).isomorphisms_iter()); done=set()
    for l in I.combinations(range(6),3):
        r=tuple(a for a in range(6) if a not in l)
        L=tuple(H[a] for a in l);R=tuple(H[a] for a in r)
        if min(len(set(L)),len(set(R)))<3:continue
        key=min(tuple(sorted(f[a] for a in L)) for f in autos)
        if key in done:continue
        done.add(key)
        A=z.transpose(l+r).reshape(1728,1728)[flip]
        desc.append((k,L,R));left.append([np.flatnonzero(row) for row in A[rep]])
        packed.append(np.packbits(A,axis=1,bitorder="little"))
K=len(desc)
entries={}
for j in range(K):
    for p in range(6):
        Z=packed[j][wire[p]]
        for i in range(K):
            Y=np.zeros((n,216),np.uint8)
            for a,ids in enumerate(left[i]):
                if ids.size:Y[a]=np.bitwise_or.reduce(Z[ids],axis=0)
            entries.setdefault(Y.tobytes(),[]).append((i,p,j))
keys=list(entries)
ix=np.array([orb[wire[p]][None,:]*1728+act[canon[wire[p]][None,:],wire[inv[t],rep][:,None]]
             for p,t in I.product(range(6),repeat=2)],np.int32).reshape(36,-1)
# Verify the transpose convention independently against full labelled matrix
# multiplication at a handful of nontrivially wired inputs.
rng=np.random.default_rng(411)
for _ in range(32):
    j=int(rng.integers(len(keys)));a,p,b=entries[keys[j]][0]
    u,v=map(int,rng.integers(6,size=2));root=int(rng.integers(n));s=int(rng.integers(1728))
    alpha=wire[u,s];beta=wire[inv[v],rep[root]]
    mids=np.flatnonzero(np.unpackbits(packed[a][alpha],bitorder="little"))
    direct=np.any((packed[b][wire[p,mids],beta//8]>>(beta%8))&1)
    pos=ix[6*u+v,root*1728+s]
    assert bool((keys[j][pos//8]>>(int(pos)%8))&1)==direct
print("splits, two-letter words, distinct exact products",K,6*K*K,len(keys),flush=True)

cpp=r'''
#include <algorithm>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <numeric>
#include <random>
#include <vector>
using namespace std;
constexpr int N=74*1728, Q=N/64, S=2048;
int main(int argc,char**argv){
 FILE*f=fopen(argv[1],"rb");assert(f);
 int K;assert(fread(&K,4,1,f)==1);
 vector<int> wt(K),ix(36*N);
 assert(fread(wt.data(),4,K,f)==size_t(K));
 assert(fread(ix.data(),4,ix.size(),f)==ix.size());
 vector<uint64_t> rows(size_t(K)*Q);
 assert(fread(rows.data(),8,rows.size(),f)==rows.size());fclose(f);
 int G=(K+63)/64;vector<int> probes(N);iota(probes.begin(),probes.end(),0);
 mt19937 gen(411);shuffle(probes.begin(),probes.end(),gen);probes.resize(S);
 vector<uint64_t> inc(G*S);vector<int> order(S),freq(S);
 for(int k=0;k<K;k++)for(int h=0;h<S;h++){
   int s=probes[h];if((rows[size_t(k)*Q+s/64]>>(s%64))&1){
     inc[(k/64)*S+h]|=1ull<<(k%64);freq[h]++;
   }
 }
 iota(order.begin(),order.end(),0);
 // Keep rare transitions in the filter as well as common ones.
 for(int i=0;i<S;i+=32)stable_sort(order.begin()+i,order.begin()+i+32,[&](int a,int b){return freq[a]>freq[b];});
 long long exact=0,empty=0,weighted=0,checked=0;
 for(int u=0;u<36;u++){
   vector<int> pos(S);for(int h=0;h<S;h++)pos[h]=ix[u*N+probes[h]];
   for(int b=0;b<K;b++){
     const uint64_t*r=&rows[size_t(b)*Q];
     int yes[S],m=0;
     for(int h:order)if((r[pos[h]/64]>>(pos[h]%64))&1)yes[m++]=h;
     for(int g=0;g<G;g++){
       uint64_t remain=(g==G-1 && K%64)?((1ull<<(K%64))-1):~0ull;
       const uint64_t*base=&inc[g*S];
       for(int h=0;h<m&&remain;h++)remain&=~base[yes[h]];
       while(remain){
         int a=64*g+__builtin_ctzll(remain);remain&=remain-1;exact++;
         const uint64_t*l=&rows[size_t(a)*Q];bool ok=false;
         for(int k=0;k<Q&&!ok;k++){
           uint64_t v=l[k];while(v){
             int s=ix[u*N+64*k+__builtin_ctzll(v)];v&=v-1;
             if((r[s/64]>>(s%64))&1){ok=true;break;}
           }
         }
         if(!ok){
           if(empty<12)printf("EMPTY %d %d %d %d\n",a,b,u/6,u%6);
           empty++;weighted+=1ll*wt[a]*wt[b];
         }
       }
     }
   }
   checked+=1ll*K*K;
 }
 printf("distinct relation comparisons %lld; exact fallback %lld; empty %lld; ordered physical four-failures %lld\n",
        checked,exact,empty,weighted);
}
'''
with tempfile.TemporaryDirectory() as tmp:
    path=Path(tmp);(path/"scan.cpp").write_text(cpp)
    with (path/"data").open("wb") as f:
        f.write(np.array([len(keys)],np.int32).tobytes())
        f.write(np.array([len(entries[k]) for k in keys],np.int32).tobytes());f.write(ix.tobytes())
        for k in keys:f.write(k)
    subprocess.run(["g++","-std=c++17","-O3",str(path/"scan.cpp"),"-o",str(path/"scan")],check=True)
    ans=subprocess.run([str(path/"scan"),str(path/"data")],capture_output=True,text=True,check=True)
    print(ans.stdout,end="")
    for line in ans.stdout.splitlines():
        if line.startswith("EMPTY "):
            a,b,p,t=map(int,line.split()[1:]);i,s,j=entries[keys[a]][0];k,v,l=entries[keys[b]][0]
            print("rebuild four-failure (graph edges,L,R,outgoing wire order)",
                  [(sorted(tiles[desc[d][0]].edges()),desc[d][1],desc[d][2],W[z])
                   for d,z in [(i,s),(j,p),(k,v),(l,t)]])
print("ordered four-tile words covered",(6*K)**4,"seconds",round(time.monotonic()-start,2))
```
