```python
from itertools import combinations_with_replacement
from collections import Counter
import networkx as nx
import subprocess, tempfile
from pathlib import Path

# Forget the identities of the four matched pairs first. This gives a
# necessary test on the heavy forest, not a restriction to seed interiors.
# Generate all two-colored tree types, including both colors of an isolate.
trees = [(1,0,()), (0,1,())]
for n in range(2,10):
    for T in nx.nonisomorphic_trees(n):
        leaves = sum(d == 1 for _,d in T.degree())
        if n-1+leaves > 10:
            continue
        col = nx.bipartite.color(T)
        sides = [[i for i in T if col[i] == j] for j in (0,1)]
        iso = nx.algorithms.isomorphism
        sym = nx.is_isomorphic(
            nx.Graph([(a,b) for a,b in T.edges()]), T)
        for flip in range(2):
            A,B = sides[flip],sides[1-flip]
            if flip and len(A)==len(B):
                U=T.copy(); W=T.copy()
                nx.set_node_attributes(U,col,"c")
                nx.set_node_attributes(W,{i:1-c for i,c in col.items()},"c")
                if nx.is_isomorphic(U,W,node_match=iso.categorical_node_match("c",0)):
                    continue
            edges=tuple((B.index(u),A.index(v)) for u in B for v in A if T.has_edge(u,v))
            trees.append((len(A),len(B),edges))
forests=[]
for i in range(len(trees)):
    for j in range(i,len(trees)):
        a,b,_=trees[i]; c,d,_=trees[j]
        if a+c>7 or b+d>8: continue
        for k in range(j,len(trees)):
            g,h,_=trees[k]
            if (a+c+g,b+d+h)!=(7,8): continue
            ox=oy=0; E=[]
            for idx in (i,j,k):
                x,y,es=trees[idx]
                E.extend((u+oy,v+ox) for u,v in es)
                ox+=x;oy+=y
            assert len(E)==12
            forests.append(E)
print("component-capacity forest orbits:",len(forests),flush=True)

# For each edge enumerate all sole-crossing (L,S,R) of its fixed heavy
# forest. A tree DP requires simultaneous side-disjointness at every star
# and pays for all its forbidden interior neighbors. At a Y tail of heavy
# degree d, at most 3+d Y vertices are internal nonneighbors; at an X
# head the analogous upper bound is 2+d. We relax the exceptional head.
# For a matching, both sides of *every* witness have size >=3:
# a pure side of size <=2 fails degree four. If mixed L has size 2,
# |LX|=|LY|=1 and |SX|=2 (the X tail has at most one interface arc).
# The Y tail then has four heavy successors. Its |R|-1=10 already uses
# its entire nonneighbor capacity, impossible with another incident edge.
# The same argument applies to a mixed R of size 2 by reversal.
cpp=r'''
#include <algorithm>
#include <array>
#include <cstdio>
#include <iostream>
#include <vector>
using namespace std;
const int X=127,Y=32640,V=32767;
int pc[32768],a[12],b[12],d[15],H[8],pred[7],sub[256],dup_[256],mdx[128],mdy[256];
struct Cut {unsigned short l,r;};
vector<Cut> pats[256][128],dom[12];
vector<int> adj[15];
int stamp[32768],tick;
void minimal(vector<int>& v){
  ++tick; vector<int> w;
  sort(v.begin(),v.end(),[](int a,int b){return pc[a]!=pc[b]?pc[a]<pc[b]:a<b;});
  for(int m:v){
    if(stamp[m]==tick)continue;
    stamp[m]=tick;
    bool ok=true;
    for(int u:w)if((m&u)==u){ok=false;break;}
    if(ok)w.push_back(m);
  }
  v.swap(w);
}
bool visited[15];
vector<int> solve(int v,int par){
  visited[v]=true;
  vector<vector<int>> kids;
  for(int e:adj[v])if(e!=par){
    auto child=solve(v==a[e]?b[e]:a[e],e);
    if(child.empty())return {};
    kids.push_back(move(child));
  }
  sort(kids.begin(),kids.end(),[](auto& a,auto& b){return a.size()<b.size();});
  vector<int> unions={0};
  int same=(v>=7?Y:X), cap=(v>=7?3:2)+d[v];
  for(auto &k:kids){
    vector<int> w;++tick;
    for(int m:unions)for(int n:k)if(!(m&n)&&pc[(m|n)&same]<=cap && stamp[m|n]!=tick){
      stamp[m|n]=tick;w.push_back(m|n);
    }
    if(w.empty())return {};
    minimal(w);unions.swap(w);
  }
  if(par<0)return {0};
  vector<int> out;
  ++tick;
  for(auto c:dom[par]){
    int side=v>=7?c.r:c.l,up=v>=7?c.l:c.r;
    if(stamp[up]==tick)continue;
    for(int m:unions)if(!(m&side)&&pc[(m|side)&same]<=cap){
      out.push_back(up);stamp[up]=tick;break;
    }
  }
  minimal(out);return out;
}
void init(){
  for(int m=1;m<=V;++m)pc[m]=pc[m>>1]+(m&1);
  for(int i=0;i<15;i++)for(int j=0;j<i;j++){
    int S=(1<<i)|(1<<j),sx=pc[S&X],free=V^S;
    for(int l=free;l;l=(l-1)&free){
      int r=free^l,lx=pc[l&X],ry=pc[r&Y];
      if(pc[l]<3||pc[r]<3)continue;
      if(lx&&ry && (lx<3-sx || ry<1+sx))continue;
      // Even if all possible X tails / Y heads are matched, their
      // internal degree requirements must fit.
      if(lx&&pc[X&r]>4)continue;
      if(ry&&pc[Y&l]>5)continue;
      pats[l>>7][r&X].push_back({(unsigned short)l,(unsigned short)r});
    }
  }
}
int main(){
  init();int n;cin>>n;array<int,5> hist={};
  for(int id=0;id<n;++id){
    fill(d,d+15,0);fill(H,H+8,0);fill(pred,pred+7,0);
    for(auto &z:adj)z.clear();for(auto &z:dom)z.clear();
    for(int e=0;e<12;++e){int u,v;cin>>u>>v;a[e]=7+u;b[e]=v;
      H[u]|=1<<v;pred[v]|=1<<u;++d[a[e]];++d[v];
      adj[a[e]].push_back(e);adj[v].push_back(e);}
    bool ok=true;
    for(int i=0;i<15;i++)if(d[i]>(i>=7?4:5))ok=false;
    for(int e=0;e<12;e++)if(d[a[e]]+d[b[e]]>6)ok=false;
    if(!ok){hist[0]++;continue;}
    mdx[0]=mdy[0]=99;
    for(int m=1;m<128;m++)mdx[m]=min(mdx[m&(m-1)],d[__builtin_ctz(m)]);
    for(int m=1;m<256;m++){
      int h=H[__builtin_ctz(m)],prev=m&(m-1);
      sub[m]=sub[prev]|h;dup_[m]=dup_[prev]|(sub[prev]&h);
      mdy[m]=min(mdy[prev],d[7+__builtin_ctz(m)]);
    }
    int ed[8][7];for(int e=0;e<12;e++)ed[a[e]-7][b[e]]=e;
    for(int ly=1;ly<256;ly++)for(int rx=1;rx<128;rx++){
      int hit=sub[ly]&rx;
      if(!hit||(hit&(hit-1))||(dup_[ly]&rx))continue;
      int v=__builtin_ctz(hit),u=__builtin_ctz(pred[v]&ly),e=ed[u][v];
      for(auto c:pats[ly][rx]){
        if(pc[c.r]-1+2*(d[7+u]-1)>10||pc[c.l]-1+2*(d[v]-1)>10)continue;
        if(pc[c.l&X]>2+mdx[rx]||pc[c.r&Y]>3+mdy[ly])continue;
        dom[e].push_back(c);
      }
    }
    for(auto &z:dom)if(z.empty())ok=false;
    if(!ok){hist[1]++;continue;}
    fill(visited,visited+15,false);
    for(int i=0;i<15&&ok;i++)if(!visited[i]&&solve(i,-1).empty())ok=false;
    if(!ok){hist[2]++;continue;}
    hist[3]++;cout<<"pass "<<id<<"\n";
  }
  cout<<"counts";for(int v:hist)cout<<" "<<v;cout<<endl;
}
'''
with tempfile.TemporaryDirectory() as td:
    root=Path(td)
    (root/"filter.cc").write_text(cpp)
    subprocess.run(["c++","-std=c++17","-O3",str(root/"filter.cc"),"-o",str(root/"filter")],check=True)
    data=str(len(forests))+"\n"+"\n".join(" ".join(f"{u} {v}" for u,v in es) for es in forests)
    res=subprocess.run([str(root/"filter")],input=data,text=True,capture_output=True,check=True,timeout=245)
ids=[int(s.split()[1]) for s in res.stdout.splitlines() if s.startswith("pass ")]
print("rejected by degree/individual cut/joint packing; survivors:",res.stdout.splitlines()[-1])
print("surviving component-size profiles:",Counter(tuple(sorted(map(len,nx.connected_components(
    nx.from_edgelist([(u+7,v) for u,v in forests[i]]+[(v,v) for v in range(15)])))) ) for i in ids))
print("first surviving heavy forests (Y-local tail,X-local head):",[forests[i] for i in ids[:3]])
```
