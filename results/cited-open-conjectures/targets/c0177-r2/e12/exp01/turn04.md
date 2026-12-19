```python
import itertools, collections, subprocess, tempfile
from pathlib import Path
import numpy as np
import networkx as nx

# Generate and consume the census in this run; no cross-run files are needed.
src = r'''
#include <algorithm>
#include <array>
#include <iostream>
#include <set>
#include <vector>
using namespace std;
using Row=array<int,12>;
int n,p; Row adj,deg; set<Row> seen;
void bfs(int i,int len,Row order,int used,Row &best){
 if(i==len){
  if(len!=n)return;
  Row s{};for(int a=0;a<n;a++)for(int b=0;b<a;b++)
   if(adj[order[a]]>>order[b]&1)s[a]|=1<<b;
  best=min(best,s);return;
 }
 int free=adj[order[i]]&~used,start=len;
 for(int k=free;k;k&=k-1)order[len++]=__builtin_ctz(k);
 do{bfs(i+1,len,order,used|free,best);}
 while(next_permutation(order.begin()+start,order.begin()+len));
}
void gen(int i,Row rem){
 if(i==n){
  Row best,order{};best.fill(32768);
  for(int v=0;v<p;v++){order[0]=v;bfs(0,1,order,1<<v,best);}
  if(best[0]==0)seen.insert(best);
  return;
 }
 vector<pair<int,int>> cells;
 for(int j=i+1;j<n;){
  int k=j+1,mask=(1<<i)-1;
  while(k<n && deg[k]==deg[j] && (adj[j]&mask)==(adj[k]&mask))++k;
  cells.emplace_back(j,k);j=k;
 }
 auto take=[&](auto &self,int c,int left)->void{
  if(c==(int)cells.size()){
   if(left)return;
   for(int j=i+1;j<n;j++)if(rem[j]>n-i-2)return;
   gen(i+1,rem);return;
  }
  auto [a,b]=cells[c];int mx=rem[a]?min(left,b-a):0;
  for(int t=0;t<=mx;t++){
   self(self,c+1,left-t);
   if(t<mx){int v=a+t;--rem[v];adj[v]|=1<<i;adj[i]|=1<<v;}
  }
  for(int v=a;v<a+mx;v++){++rem[v];adj[v]^=1<<i;adj[i]^=1<<v;}
 };
 take(take,0,rem[i]);
}
int D[12][12],rad[4]={1,1,2,3},m[4],banv[12][4],port[3],L[3][4][4096];
set<int> joint;long long ways;
void visit(int i){
 if(i==n){
  int key=0;for(int j=p-1;j>=0;j--){
   int q=0;for(int c=0;c<4;c++)q=q*(rad[c]+2)+L[j][c][m[c]];
   key=key*180+q;
  }
  joint.insert(key);++ways;return;
 }
 for(int c=0;c<4;c++)if(!(m[c]&banv[i][c])){
  m[c]^=1<<i;visit(i+1);m[c]^=1<<i;
 }
}
void record(Row s){
 int dd[12]{};
 for(int i=0;i<n;i++)for(int j=0;j<n;j++)D[i][j]=(i==j?0:30);
 for(int i=0;i<n;i++)for(int j=0;j<i;j++)if(s[i]>>j&1){
  D[i][j]=D[j][i]=1;++dd[i];++dd[j];
 }
 for(int k=0;k<n;k++)for(int i=0;i<n;i++)for(int j=0;j<n;j++)
  D[i][j]=min(D[i][j],D[i][k]+D[k][j]);
 for(int i=0,h=0;i<n;i++){
  if(dd[i]==2)port[h++]=i;
  for(int c=0;c<4;c++){
   banv[i][c]=0;
   for(int j=0;j<i;j++)if(D[i][j]<=rad[c])banv[i][c]|=1<<j;
  }
 }
 for(int j=0;j<p;j++)for(int c=0;c<4;c++){
  L[j][c][0]=rad[c]+1;
  for(int b=1;b<(1<<n);b++)L[j][c][b]=min(L[j][c][b&(b-1)],D[port[j]][__builtin_ctz(b)]);
 }
 ways=0;joint.clear();visit(0);
 cout<<n<<" "<<p<<" "<<ways;
 for(int i=0;i<n;i++)cout<<" "<<s[i];
 for(int i=0;i<p;i++)for(int j=0;j<i;j++)cout<<" "<<D[port[i]][port[j]];
 for(int key:joint)cout<<" "<<key;
 cout<<"\n";
}
int main(){
 for(n=3;n<=12;n++)for(p=1;p<=min(3,n);p++)if((3*n-p)%2==0){
  seen.clear();adj.fill(0);deg.fill(3);fill_n(deg.begin(),p,2);
  gen(0,deg);for(auto s:seen)record(s);
 }
}
'''
with tempfile.TemporaryDirectory() as td:
    path=Path(td)
    (path/"c.cpp").write_text(src)
    subprocess.run(["g++","-std=c++17","-O3",str(path/"c.cpp"),"-o",str(path/"c")],check=True)
    data=subprocess.check_output([str(path/"c")]).splitlines()
rad=(1,1,2,3)
V=list(itertools.product(*(range(r+2) for r in rad)))
VA=np.array(V)
ok=np.all(VA[:,None,:]+VA[None,:,:]+1>np.array(rad),axis=2)
def tri(S):
    for hub in itertools.combinations(range(4),3):
        ways=[[q for q in S if all(V[q][c]+1+(j!=i)>rad[c] for j,c in enumerate(hub))]
              for i in range(3)]
        if all(ways) and sum(all(V[q][3]==0 for q in qs) for qs in ways)<=1:return hub
    return None
seeds={}; ops={}; stats={}; near=collections.Counter(); ctx=set()
for line in data:
    n,p,ways,*z=map(int,line.split());rows=tuple(z[:n]);d=z[n:n+p*(p-1)//2];keys=z[n+len(d):]
    assert ways>0
    prof=np.array([(np.array(keys,dtype=np.int32)//180**i)%180 for i in range(p)],dtype=np.uint8)
    ctx.update(map(int,np.unique(prof)))
    count=stats.setdefault((n,p),[0,0,0]);count[0]+=1;count[1]+=ways;count[2]+=len(keys)
    if p==1:
        s=frozenset(keys);seeds.setdefault(s,(n,rows))
        nb=[j for j in range(1,n) if rows[j]&1];a,b=nb
        near[n,bool(rows[b]>>a&1),max(V[q][2] for q in s)<=1,max(V[q][3] for q in s)<=2]+=1
    else:
        ds=np.zeros((p,p),dtype=int)
        for (i,j),v in zip(((i,j) for i in range(p) for j in range(i)),d):ds[i,j]=ds[j,i]=v
        for r in range(p):
            x=[i for i in range(p) if i!=r]; o=[r]+x
            dist=tuple(min(3,int(ds[r,i])) for i in x)+(tuple([int(ds[x[0],x[1]]==1)]) if p==3 else ())
            tab=np.unique(prof[o].T,axis=0)
            ops.setdefault((p,dist,tab.tobytes()),(tab,n,rows,o))
print("census (order,ports): [graphs,colourings,joint rows]",stats)
atlas=collections.Counter()
for g in nx.graph_atlas_g():
    if g and nx.is_connected(g):
        ds=list(dict(g.degree()).values())
        if set(ds)<={2,3} and 1<=ds.count(2)<=3:atlas[len(g),ds.count(2)]+=1
assert {k:v[0] for k,v in stats.items() if k[0]<=7}==dict(atlas)
def sig(q):return 3*(V[q][2]==0)+min(2,V[q][3])
def effect(S):
    return tuple(sum(1<<t for t in {sig(q) for q in S if ok[k,q]}) for k in sorted(ctx))
print("near counts (n,parallel,A forced,B forced)",dict(near))
print("seeds",len(seeds),"effects",len({effect(s) for s in seeds}),"triangle failures",sum(tri(s) is None for s in seeds))
print("contexts",len(ctx),"unique rooted operators",collections.Counter(k[0] for k in ops))
core=set.intersection(*(set(s) for s in seeds))
print("seed intersection",sorted(V[q] for q in core),"triangle",tri(core))
# Compute the uniform profile invariant: even a child restricted to this core
# must supply every profile in the core at the next root.
def core_effect(core):
    a=np.zeros((6,180),dtype=bool)
    for q in core:a[sig(q)]|=ok[:,q]
    return a
def output(tab,dist,E):
    p=tab.shape[1]; out=set()
    for ts in itertools.product(range(6),repeat=p-1):
        if p==3 and dist[-1] and ts==(0,0):continue
        keep=np.ones(len(tab),dtype=bool)
        for i,t in enumerate(ts):keep &= E[t,tab[:,i+1]]
        if not keep.any():continue
        codes=np.unique(tab[keep,0]);v=VA[codes].copy()
        for i,t in enumerate(ts):
            if t>=3:v[:,2]=np.minimum(v[:,2],dist[i]+1)
            v[:,3]=np.minimum(v[:,3],dist[i]+1+t%3)
        out.update(map(int,((v[:,0]*3+v[:,1])*4+v[:,2])*5+v[:,3]))
    return out
while core:
    E=core_effect(core); nxt=core.copy()
    for (p,dist,_),(tab,*_) in ops.items():
        nxt.intersection_update(output(tab,dist,E))
        if not nxt:break
    print("invariant iteration",len(core),"->",len(nxt),"triangle",tri(nxt),flush=True)
    if core==nxt:break
    core=nxt
print("fixed core",sorted(V[q] for q in core))
```

