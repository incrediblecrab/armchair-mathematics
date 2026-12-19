```python
# Exhaust the girth >=7 part of the remaining bridgeless shard, without
# needing a census generator. A radius-three ball has 1+3+6+12 vertices.
# Only its twelve leaves can have further incidences. The other four
# vertices induce a forest, and each touches at most one leaf per branch
# (two in the same branch would give a cycle of length at most six).
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess, hashlib
from collections import Counter
import networkx as nx
from pysat.solvers import Solver
from itertools import combinations, permutations

src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <string>
#include <vector>
using namespace std;
using U=uint32_t;
using H=uint64_t;
using G=array<U,26>;
G g{};
int pc(U x){return __builtin_popcount(x);}
int idx(U x){return __builtin_ctz(x);}
U bit(int i){return U(1)<<i;}
void edge(int i,int j){g[i]^=bit(j);g[j]^=bit(i);}
U expand(U x){U t=x;while(x){t|=g[idx(x)];x&=x-1;}return t;}
U ball(int i,int k){U x=bit(i);while(k--)x=expand(x);return x;}
struct Pat {array<int,4> f;int mask;};
vector<Pat>P;
struct Rep{G a;array<H,26> sig;};
map<array<H,26>,vector<Rep>> reps;
long long starts,full;
H mix(H v){v^=v>>30;v*=0xbf58476d1ce4e5b9ULL;v^=v>>27;
 v*=0x94d049bb133111ebULL;return v^(v>>31);}
bool iso(const Rep&r,const array<H,26>&s,U todo,U used,array<int,26>&m){
 if(!todo)return true;
 int bv=-1,bc=27;U bd=0;
 for(U t=todo;t;t&=t-1){int v=idx(t);U d=0;
  for(int j=0;j<26;j++)if(!(used&bit(j))&&s[v]==r.sig[j]){
   bool ok=true;
   for(U q=((1u<<26)-1)^todo;q;q&=q-1){int u=idx(q);
    if(bool(g[v]&bit(u))!=bool(r.a[j]&bit(m[u]))){ok=false;break;}}
   if(ok)d|=bit(j);
  }
  int c=pc(d);if(!c)return false;if(c<bc){bc=c;bd=d;bv=v;if(c==1)break;}
 }
 for(;bd;bd&=bd-1){int j=idx(bd);m[bv]=j;
  if(iso(r,s,todo^bit(bv),used|bit(j),m))return true;}
 return false;
}
void record(){
 if(pc(ball(0,26))!=26)return;
 full++;array<H,26>s{},next;
 for(int i=0;i<26;i++){U x=bit(i);for(int k=0;k<6;k++){
  x=expand(x);s[i]=32*s[i]+pc(x);}}
 for(int it=0;it<4;it++){
  for(int i=0;i<26;i++){H z[3];int k=0;
   for(U q=g[i];q;q&=q-1)z[k++]=s[idx(q)];
   assert(k==3);sort(z,z+3);H h=mix(s[i]);for(H v:z)h=mix(h^v);next[i]=h;}
  s=next;
 }
 auto key=s;sort(key.begin(),key.end());
 array<int,26>m{};for(const Rep&r:reps[key])
  if(iso(r,s,(1u<<26)-1,0,m))return;
 reps[key].push_back({g,s});
 string code(1,char(63+26));int w=0,k=0;
 for(int j=1;j<26;j++)for(int i=0;i<j;i++){w=2*w+bool(g[i]&bit(j));
  if(++k==6){code+=char(63+w);w=k=0;}}
 if(k)code+=char(63+(w<<(6-k)));cout<<code<<'\n';
}
void finish(){
 U free=0;for(int i=10;i<22;i++)if(pc(g[i])<3)free|=bit(i);
 if(!free){record();return;}
 int best=100,u=-1,need=0;U choices=0;
 for(U q=free;q;q&=q-1){int i=idx(q),n=3-pc(g[i]);
  U t=free&~ball(i,5);int c=pc(t);if(c<n)return;
  int cost=n==1?c:c*(c-1)/2;
  if(cost<best){best=cost;u=i;choices=t;need=n;}
 }
 for(U t=choices;t;t&=t-1){int v=idx(t);edge(u,v);
  if(need==1)finish();else{
   U f=(t&(t-1))&~ball(u,5);
   for(;f;f&=f-1){int w=idx(f);edge(u,w);finish();edge(u,w);}
  }
  edge(u,v);
 }
}
void run(vector<pair<int,int>> forest){
 for(auto [u,v]:forest)edge(22+u,22+v);
 int req[4];for(int i=0;i<4;i++)req[i]=3-pc(g[22+i]);
 for(int a=0;a<(int)P.size();a++)for(int b=a;b<(int)P.size();b++){
  int want=0;bool ok=true;for(int t=0;t<4;t++){
   int h=req[t]-((P[a].mask>>t)&1)-((P[b].mask>>t)&1);
   if(h!=0&&h!=1){ok=false;break;}want|=h<<t;
  }
  if(!ok)continue;
  for(int c=b;c<(int)P.size();c++)if(P[c].mask==want){
   vector<pair<int,int>> e;int I[]={a,b,c};bool f=true;
   for(int j=0;j<3&&f;j++)for(int t=0;t<4;t++){
    int l=P[I[j]].f[t];if(l==4)continue;int u=10+4*j+l,v=22+t;
    if(ball(u,5)&bit(v)){f=false;break;}edge(u,v);e.emplace_back(u,v);
   }
   if(f){starts++;finish();}
   for(auto [u,v]:e)edge(u,v);
  }
 }
 for(auto [u,v]:forest)edge(22+u,22+v);
}
int main(){
 for(int j=0;j<3;j++){edge(0,1+j);
  for(int k=0;k<2;k++){int u=4+2*j+k;edge(1+j,u);
   for(int l=0;l<2;l++)edge(u,10+4*j+2*k+l);}}
 for(int w=0;w<625;w++){
  array<int,4> f{},z;int deg[5]={},x=w,mask=0;
  for(int i=0;i<4;i++){f[i]=x%5;x/=5;deg[f[i]]++;if(f[i]<4)mask|=1<<i;}
  if(*max_element(deg,deg+4)>2)continue;
  bool least=true;for(int s=0;s<8;s++){
   for(int i=0;i<4;i++){int v=f[i];z[i]=v==4?4:
    (2*((v/2)^((s>>2)&1))+((v%2)^((s>>(v/2))&1)));}
   if(z<f)least=false;
  }
  if(least)P.push_back({f,mask});
 }
 run({});run({{0,1}});run({{0,1},{2,3}});run({{0,1},{1,2}});
 run({{0,1},{1,2},{2,3}});run({{0,1},{0,2},{0,3}});
 cerr<<"branch patterns "<<P.size()<<", admissible starts "<<starts
     <<", connected completions before exact isomorphism "<<full<<endl;
}
'''
with TemporaryDirectory() as td:
    f=Path(td)/"g7.cpp"; f.write_text(src)
    exe=td+"/g7"
    subprocess.run(["g++","-std=c++17","-O3",str(f),"-o",exe],check=True)
    r=subprocess.run([exe],text=True,capture_output=True,check=True,timeout=245)
print(r.stderr.strip())
codes=sorted(r.stdout.splitlines())
print("distinct order-26 graphs of girth >=7:",len(codes),flush=True)

def classify(G):
    # x[v,i] is a one-hot vertex colour. Neighbour triples may be
    # neither monochromatic nor rainbow. Use all 26 colours on fallback.
    for k in (4,26):
        def x(v,i): return 1+k*v+i
        with Solver(name="g4",with_proof=True) as S:
            for v in G:
                S.add_clause([x(v,i) for i in range(k)])
                for i,j in combinations(range(k),2):S.add_clause([-x(v,i),-x(v,j)])
                a,b,c=G[v]
                for i in range(k):S.add_clause([-x(a,i),-x(b,i),-x(c,i)])
                for i,j,l in permutations(range(k),3):
                    S.add_clause([-x(a,i),-x(b,j),-x(c,l)])
            for u,v in G.edges:
                for i in range(k):S.add_clause([-x(u,i),-x(v,i)])
            S.add_clause([x(0,0)])
            S.add_clause([x(next(iter(G[0])),1)])
            if S.solve():
                M=set(S.get_model())
                w=[next(i for i in range(k) if x(v,i) in M) for v in range(len(G))]
                assert all(w[u]!=w[v] for u,v in G.edges)
                assert all(len({w[u] for u in G[v]})==2 for v in G)
                return k,w,None if k==4 else proof
            if k==4:proof=S.get_proof()
    return 0,None,None

H=Counter(); digest=hashlib.sha256()
for code in codes:
    G=nx.from_graph6_bytes(code.encode());assert len(G)==26 and nx.is_connected(G)
    assert all(G.degree(v)==3 for v in G)
    for u,v in list(G.edges):
        G.remove_edge(u,v)
        assert v not in nx.single_source_shortest_path_length(G,u,cutoff=5)
        G.add_edge(u,v)
    k,w,proof=classify(G)
    H[(bool(list(nx.bridges(G))),k)]+=1
    digest.update((code+" "+str(w)+"\n").encode())
    if k==26:print("COUNTEREXAMPLE:",code,w,"four-UNSAT proof:",proof,flush=True)
print("(has bridge, palette result) counts:",dict(H))
print("SHA256 of sorted graph6 + checked witness records:",digest.hexdigest())
```
