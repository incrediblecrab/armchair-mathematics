```python
import os, subprocess, tempfile
from pathlib import Path
from itertools import combinations, permutations, product
from collections import Counter
import networkx as nx
from pysat.solvers import Solver

def graph(cycles, paths):
    g = nx.Graph()
    for c in cycles: nx.add_cycle(g,c)
    for p in paths: nx.add_path(g,p)
    return g

A=graph([(0,1,8),(3,9,5,10),(6,7,11)],[(0,6),(1,2,3),(2,4,5),(4,7)])
ap=(11,8,10,9)
bridges=set(map(frozenset,nx.bridges(A)))
cuts=sorted(tuple(sorted(e)) for e in A.edges if not set(e)&set(ap) and frozenset(e) not in bridges)
K=nx.Graph([(0,1)])
for t,(a,b) in enumerate([(0,2),(0,3),(1,2),(1,3),(2,3)],4): nx.add_path(K,[a,t,b])
def canon(w):
    d={}
    return tuple(d.setdefault(x,len(d)) for x in w)
def cnf(g,ports):
    n=len(g); adj=[list(g[v]) for v in range(n)]
    for i,v in enumerate(ports): adj[v].append(n+i)
    L=lambda v,a:4*v+a+1
    f=[]
    for v in range(n+len(ports)):
        row=[L(v,a) for a in range(4)]
        f.append(row); f.extend([-a,-b] for a,b in combinations(row,2))
    for v,(x,y,z) in enumerate(adj):
        for u in (x,y,z):
            if v<u: f.extend([-L(v,a),-L(u,a)] for a in range(4))
        for a,b,c in list(permutations(range(4),3))+[(a,)*3 for a in range(4)]:
            f.append([-L(x,a),-L(y,b),-L(z,c)])
    return f,L
P=list(range(4,9))
W=sorted({canon(x for ab in q for x in ab) for q in product(list(permutations(range(4),2)),repeat=3)})
f,L=cnf(K,P)
with Solver(name='g4',bootstrap_with=f) as s:
    for tri in combinations(range(5),3):
        vs=[v for i in tri for v in (9+i,P[i])]
        bad=[w for w in W if not s.solve(assumptions=[L(v,a) for v,a in zip(vs,w)])]
        print('K reversed triple',tri,'accepted',len(W)-len(bad),'/',len(W),'missing', [''.join(map(str,w)) for w in bad],flush=True)

# Exact meet in the middle: enumerate all frontiers after the first two rungs.
# A third rung, and the optional fourth, are tested by full transitions. Stop
# scanning a frontier only once every simple closure already has a witness.
src=r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <random>
#include <set>
#include <vector>
using namespace std;
using Six=array<int,6>;
using Four=array<int,4>;
constexpr int M=2985984, ALL=(1<<15)-1;
int tok[4][4], a[12],b[12],pow12[6],idx[M],ii[15],jj[15],keep[15];
vector<Six> W;
vector<Four> tr[15];
vector<uint16_t> cl;
vector<array<uint16_t,15>> one;
mt19937 rng(4001);
int code(Six const&w){int z=0;for(int j=5;j>=0;--j)z=12*z+w[j];return z;}
vector<pair<int,int>> edges;
vector<int> adj[12]; int p[6],color[12],portindex[12];
vector<char> seed;
void assign_ext(int i,Six&w){
 if(i==6){seed[idx[code(w)]]=1;return;}
 int v=p[i],x=color[v],y=color[adj[v][0]],z=color[adj[v][1]];
 for(int h=0;h<4;h++)if(h!=x && (y==z ? h!=y : (h==y||h==z))){
  w[i]=tok[x][h];assign_ext(i+1,w);
 }
}
void dfs(int i,int mx){
 if(i==12){Six w;assign_ext(0,w);return;}
 for(int c=0;c<=min(mx+1,3);c++){
  bool ok=true; color[i]=c;
  for(int j:adj[i]){
   if(j<i && color[j]==c){ok=false;break;}
   if(portindex[j]<0){
    int u=adj[j][0],v=adj[j][1],w=adj[j][2];
    if(max({u,v,w})<=i){
     int k=(color[u]==color[v])+(color[u]==color[w])+(color[v]==color[w]);
     if(k!=1){ok=false;break;}
    }
   }
  }
  if(ok)dfs(i+1,max(mx,c));
 }
}
vector<int> marks;int stamp=0;
vector<int> step(const vector<int>&F,int r){
 vector<int> out; ++stamp;
 for(int w:F)for(int v:tr[r][w]){
  if(v<0)break;
  if(marks[v]!=stamp){marks[v]=stamp;out.push_back(v);}
 }
 return out;
}
int advance_adj(int m,int r){return (m&keep[r])|(1<<r);}
int main(){
 int m;cin>>m;while(m--){int u,v;cin>>u>>v;edges.emplace_back(u,v);}
 for(int i=0;i<4;i++)cin>>p[i];
 int t=0;for(int x=0;x<4;x++)for(int y=0;y<4;y++)if(x!=y){
  tok[x][y]=t;a[t]=x;b[t++]=y;
 }
 int z=0;for(int i=0;i<6;i++)for(int j=i+1;j<6;j++){ii[z]=i;jj[z++]=j;}
 for(int r=0;r<15;r++)for(int s=0;s<15;s++)if(ii[r]!=ii[s]&&ii[r]!=jj[s]&&jj[r]!=ii[s]&&jj[r]!=jj[s]) keep[r]|=1<<s;
 fill(idx,idx+M,-1);pow12[0]=1;for(int i=1;i<6;i++)pow12[i]=12*pow12[i-1];
 for(int n=0;n<M;n++)if(idx[n]<0){
  int k=n,id=W.size();Six w,v;for(int&q:w){q=k%12;k/=12;}W.push_back(w);
  Four perm={0,1,2,3};
  do{for(int j=0;j<6;j++)v[j]=tok[perm[a[w[j]]]][perm[b[w[j]]]];
   idx[code(v)]=id;
  }while(next_permutation(perm.begin(),perm.end()));
 }
 const int N=W.size();cl.resize(N);one.resize(N);marks.resize(N);
 for(int r=0;r<15;r++){
  tr[r].resize(N);int i=ii[r],j=jj[r];
  for(int n=0;n<N;n++){
   const auto &w=W[n];int h=w[i],k=w[j],x=a[h],y=b[h],u=a[k],v=b[k];
   if(x==v&&y==u)cl[n]|=1<<r;
   auto &o=tr[r][n];o.fill(-1);if(y==v)continue;
   int count=0,c0=code(w)-h*pow12[i]-k*pow12[j];
   for(int e=0;e<4;e++)if(e!=y && (x==v?e!=x:(e==x||e==v)))
    for(int f=0;f<4;f++)if(f!=v && (u==y?f!=u:(f==u||f==y)))
     o[count++]=idx[c0+tok[y][e]*pow12[i]+tok[v][f]*pow12[j]];
   assert(count==4);
  }
 }
 for(int n=0;n<N;n++)for(int r=0;r<15;r++)for(int v:tr[r][n])if(v>=0)one[n][r]|=cl[v];
 cout<<"six directed-edge orbits "<<N<<endl;
 int nc;cin>>nc;
 while(nc--){
  cin>>p[4]>>p[5];for(auto&l:adj)l.clear();
  for(auto [u,v]:edges)if(!((u==p[4]&&v==p[5])||(u==p[5]&&v==p[4]))){
   adj[u].push_back(v);adj[v].push_back(u);
  }
  fill(portindex,portindex+12,-1);for(int i=0;i<6;i++)portindex[p[i]]=i;
  seed.assign(N,0);dfs(0,-1);
  vector<int> F;for(int n=0;n<N;n++)if(seed[n])F.push_back(n);
  int adj0=0;
  for(int r=0;r<15;r++){auto&l=adj[p[ii[r]]];if(find(l.begin(),l.end(),p[jj[r]])!=l.end())adj0|=1<<r;}
  long long valid[2]={},fail[2]={},inspected=0;
  for(int r1=0;r1<15;r1++){auto F1=step(F,r1);int adj1=advance_adj(adj0,r1);
   for(int r2=0;r2<15;r2++){auto F2=step(F1,r2);int adj2=advance_adj(adj1,r2);
    shuffle(F2.begin(),F2.end(),rng);
    for(int r3=0;r3<15;r3++){
     int adj3=advance_adj(adj2,r3),need3=ALL^adj3,need4[15],rem=0;
     valid[0]+=__builtin_popcount(need3);
     for(int s=0;s<15;s++){need4[s]=ALL^advance_adj(adj3,s);
      valid[1]+=__builtin_popcount(need4[s]);rem|=need4[s];}
     for(int w:F2){
      ++inspected;
      for(int v:tr[r3][w])if(v>=0){need3&=~cl[v];for(int s=0;s<15;s++)need4[s]&=~one[v][s];}
      rem=need3;for(int h:need4)rem|=h;if(!rem)break;
     }
     if(need3 && fail[0]<6)cout<<"3-miss "<<p[4]<<","<<p[5]<<" "<<r1<<","<<r2<<","<<r3<<" closure_mask "<<need3<<endl;
     fail[0]+=__builtin_popcount(need3);
     for(int s=0;s<15;s++){
      if(need4[s] && fail[1]<6)cout<<"4-miss "<<p[4]<<","<<p[5]<<" "<<r1<<","<<r2<<","<<r3<<","<<s<<" closure_mask "<<need4[s]<<endl;
      fail[1]+=__builtin_popcount(need4[s]);
     }
    }
   }
  }
  cout<<"cut "<<p[4]<<","<<p[5]<<" seed "<<F.size()<<" valid3/fail3 "<<valid[0]<<"/"<<fail[0]<<" valid4/fail4 "<<valid[1]<<"/"<<fail[1]<<" scan "<<inspected<<endl;
 }
}
'''
with tempfile.TemporaryDirectory() as d:
    name=Path(d)/'r.cpp'; name.write_text(src); exe=Path(d)/'r'
    subprocess.run(['g++','-O3','-std=c++17',str(name),'-o',str(exe)],check=True)
    data=[len(A.edges),*(x for e in A.edges for x in e),*ap,len(cuts),*(x for e in cuts for x in e)]
    subprocess.run([str(exe)],input=' '.join(map(str,data)),text=True,check=True)
```
