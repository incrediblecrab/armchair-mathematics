```python
from pathlib import Path
from collections import Counter
import itertools, json, subprocess, shutil
import networkx as nx

W = Path("/tmp/mc3-ap-reconstruct-s2gwvywd")
cores = json.loads((W/"cores.json").read_text())
with (W/"coreinput").open("w") as f:
    print(len(cores), file=f)
    for g in cores:
        v = len(g)
        H = nx.Graph()
        H.add_nodes_from(range(v))
        H.add_edges_from((i,j) for i in range(v) for j in range(i) if not (g[i] >> j & 1))
        cl = [sum(1 << i for i in c) for c in nx.find_cliques(H)]
        print(v, *g, len(cl), *cl, file=f)

src = r'''
#include <algorithm>
#include <array>
#include <cstdio>
#include <cstdlib>
#include <iostream>
#include <fstream>
#include <vector>
#include <string>
using namespace std;
int v,N,E,D,idx,g[24],w[24],sl[512],ordr[24],deg[24],cl[512],nc;
vector<int> inc[24];
long long sols[3],calls;
ofstream out;
void dfs(int k,int left,int edges){
  ++calls;
  if(!left){
    if(edges>=E){
      out<<N<<" "<<idx<<" "<<edges;
      for(int j=0;j<v;j++) out<<" "<<w[j];
      out<<"\n"; ++sols[0];
    }
    return;
  }
  if(k==v || edges+left*D<E) return;
  // All remaining extra vertices must fit the unspent capacities.
  int caps[24],sum=0; unsigned rest=0;
  for(int j=k;j<v;j++){
    int i=ordr[j],u=left;
    for(int h:inc[i]) u=min(u,sl[h]);
    caps[j]=u; sum+=u; if(u) rest|=1u<<i;
  }
  if(sum<left) return;
  for(int h=0;h<nc;h++) if(!(rest & ~cl[h]) && sl[h]<left) return;
  int i=ordr[k],u=caps[k];
  for(int h:inc[i]) sl[h]-=u;
  w[i]+=u;
  for(int j=0;j<v;j++) if((g[i]>>j)&1) deg[j]+=u;
  for(int t=u;t>=0;t--){
    if(sum-u>=left-t) dfs(k+1,left-t,edges+t*deg[i]);
    if(t){for(int h:inc[i]) ++sl[h]; --w[i]; for(int j=0;j<v;j++) if((g[i]>>j)&1) --deg[j];}
  }
}
int main(int argc,char**argv){
  ifstream f(argv[1]);out.open(argv[2]); int ng;f>>ng;
  for(idx=0;idx<ng;idx++){
    f>>v;for(int i=0;i<v;i++){f>>g[i];inc[i].clear();}
    f>>nc;if(nc>512) abort();
    for(int h=0;h<nc;h++){f>>cl[h];for(int i=0;i<v;i++) if(cl[h]>>i&1) inc[i].push_back(h);}
    for(int n:{27,29,30}){
      N=n;D=n==27?11:12;E=n==27?136:n==29?153:171;
      bool ok=true;int base=0;
      for(int h=0;h<nc;h++){sl[h]=D-__builtin_popcount(cl[h]); if(sl[h]<0) ok=false;}
      for(int i=0;i<v;i++){w[i]=1;ordr[i]=i;deg[i]=__builtin_popcount(g[i]);base+=deg[i];}
      stable_sort(ordr,ordr+v,[&](int a,int b){return inc[a].size()>inc[b].size();});
      if(ok) dfs(0,N-v,base/2);
    }
  }
  cout<<"weighted search nodes "<<calls<<" raw profiles "<<sols[0]<<"\n";
}
'''
(W/"weight.cc").write_text(src)
subprocess.run([shutil.which("g++") or "clang++","-O3","-std=c++17",str(W/"weight.cc"),"-o",str(W/"weight")],check=True)
p=subprocess.Popen([str(W/"weight"),str(W/"coreinput"),str(W/"weighted")],stdout=subprocess.PIPE,text=True)
try:
    log,_=p.communicate(timeout=160)
except subprocess.TimeoutExpired:
    p.kill(); log,_=p.communicate()
print("weight exit",p.returncode,log)
raw=Counter()
with (W/"weighted").open() as f:
    for row in f:
        t=list(map(int,row.split()))
        if len(t)>=3 and len(t)==3+len(cores[t[1]]):
            raw[t[0],len(cores[t[1]])]+=1
print("raw weight profiles (N,core order):",sorted(raw.items()))

# Try an inherited order first, only on reconstructed cores with feasible weights.
seed = "37373737373764066666255225522525"
pairs = {"01","02","06","13","14","23","27","35","45","47","56","67"}
G = nx.Graph()
G.add_nodes_from(range(8))
G.add_edges_from((int(a),int(b)) for a,b in pairs)
maps = {}
for i,g in enumerate(cores):
    if len(g)!=8: continue
    H=nx.Graph()
    H.add_nodes_from(range(8))
    H.add_edges_from((j,k) for j in range(8) for k in range(j) if g[j]>>k&1)
    iso=nx.isomorphism.GraphMatcher(H,G)
    if iso.is_isomorphic(): maps[i]=[iso.mapping[j] for j in range(8)]
weights={n:set() for n in (27,29,30)}
with (W/"weighted").open() as f:
    for row in f:
        t=list(map(int,row.split()))
        if len(t)!=11 or t[1] not in maps: continue
        x=[0]*8
        for a,b in zip(maps[t[1]],t[3:]): x[a]=b
        weights[t[0]].add(tuple(x))
def pathmax(s):
    col=[1]*len(s); best=1
    for i in reversed(range(len(s))):
        row=1
        for j in range(i+1,len(s)):
            if not G.has_edge(s[i],s[j]):
                l=1+col[j]; r=1+row
                if l>row: row=l
                if r>col[j]: col[j]=r
                if l>best: best=l
    return best
for n,ell in ((30,13),(29,13),(27,12)):
    # Enumerate distinct subsequences once, not deletions of identical consecutive letters.
    digits=list(map(int,seed)); cnt=[digits.count(i) for i in range(8)]
    tested=Counter(); found=[]
    def visit(start,remaining,deleted):
        if not remaining:
            if tuple(cnt) not in weights[n]: return
            s=[a for j,a in enumerate(digits) if j not in deleted]
            m=pathmax(s); tested[m]+=1
            if m<ell and not found: found.append("".join(map(str,s)))
            return
        for i in range(start,len(digits)-remaining+1):
            if i>start and digits[i]==digits[i-1]: continue
            cnt[digits[i]]-=1
            visit(i+1,remaining-1,deleted|{i})
            cnt[digits[i]]+=1
    visit(0,len(seed)-n,set())
    print(n,"seed orders by exact max AP",sorted(tested.items()),"first avoider",found,flush=True)
```
