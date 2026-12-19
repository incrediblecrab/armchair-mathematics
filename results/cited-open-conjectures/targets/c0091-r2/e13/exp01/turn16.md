```python
# Exhaust the order-26 graphs having a perfect matching whose removal leaves
# two 13-cycles, with every matching edge going between the cycles. These
# are bridgeless, nonbipartite and diamond-free. Count marked decompositions
# up to isomorphism; independently reconcile their orbit sizes with 13!.
from pathlib import Path
from tempfile import TemporaryDirectory
from itertools import combinations, permutations
from math import factorial
import subprocess
import networkx as nx
from pysat.solvers import Solver

src=r'''
#include <algorithm>
#include <cassert>
#include <cstdio>
using namespace std;
constexpr int n=13;
int w[n],inv[n],c[26],A[26][3],dif[n][n],step[n][n],d;
long long reps[4],label[4],stab[1353];
int cyc(int i){return (i+26)%13;}
int pc(int m){return __builtin_popcount((unsigned)m);}

// Lexicographic minimum under both dihedral actions and exchanging cycles.
// Once the source start and direction are chosen, normalization fixes the
// target translation; just one target direction can attain second entry d.
int stabilizer(){
 int ties=0;
 for(const int*t:{w,inv})for(int i=0;i<n;i++)for(int s:{1,-1}){
  int delta=dif[t[i]][t[cyc(i+s)]];
  int dir=delta<=6?1:-1;
  int b=min(delta,13-delta);
  if(b<d)return 0;
  if(b>d)continue;
  bool eq=true;
  for(int j=2;j<n;j++){
   int v=t[cyc(i+s*j)],a=dir==1?dif[t[i]][v]:dif[v][t[i]];
   if(a<w[j])return 0;
   if(a>w[j]){eq=false;break;}
  }
  ties+=eq;
 }
 return ties;
}
bool check(){
 for(int i=0;i<26;i++){
  int m=0;for(int u:A[i]){if(c[u]==c[i])return false;m|=1<<c[u];}
  if(pc(m)!=2)return false;
 }
 return true;
}
// Align one exceptional vertex on each odd cycle across a matching edge.
// All other vertices alternate between disjoint pairs of colours.
bool aligned(){
 for(int z=0;z<n;z++){
  int t=w[z],p=dif[t][w[cyc(z+1)]]&1,q=dif[z][inv[cyc(t+1)]]&1;
  if((dif[t][w[cyc(z-1)]]&1)!=p||(dif[z][inv[cyc(t-1)]]&1)!=q)continue;
  for(int i=0;i<n;i++){
   c[i]=i==z?2:((dif[z][i]&1)^q);
   c[n+i]=i==t?0:2+((dif[t][i]&1)^p);
  }
  assert(check());return true;
 }
 return false;
}
// Keep only the first cycle's one-defect pattern. Each matching partner
// now has exactly two possible colours. Search those lists around its cycle.
int opts[n],ext[n],bcol[n];
bool row(int a,int b,int x){return pc((1<<a)|(1<<b)|(1<<x))==2;}
bool around(int j){
 if(j==n)return bcol[12]!=bcol[0]&&row(bcol[11],bcol[0],ext[12])
                                  &&row(bcol[12],bcol[1],ext[0]);
 for(int m=opts[j];m;m&=m-1){
  int a=__builtin_ctz((unsigned)m);
  if(j&&a==bcol[j-1])continue;
  if(j>=2&&!row(bcol[j-2],a,ext[j-1]))continue;
  bcol[j]=a;if(around(j+1))return true;
 }
 return false;
}
bool onecycle(){
 for(int side:{0,1})for(int z=0;z<n;z++){
  const int*t=side?inv:w;int off=side*n,opp=n-off;
  for(int i=0;i<n;i++)c[off+i]=i==z?2:(dif[z][i]&1);
  for(int i=0;i<n;i++){
   int p=c[off+i],a=c[off+cyc(i-1)],b=c[off+cyc(i+1)];
   opts[t[i]]= a==b ? 15^(1<<p)^(1<<a) : (1<<a)|(1<<b);
   ext[t[i]]=p;
  }
  if(around(0)){
   for(int i=0;i<n;i++)c[opp+i]=bcol[i];
   assert(check());return true;
  }
 }
 return false;
}
bool valid(int u,int a){
 for(int v:A[u]){
  if(c[v]==a)return false;
  int m=1<<a,k=1;
  for(int t:A[v])if(t!=u&&c[t]>=0){m|=1<<c[t];k++;}
  if(pc(m)>2||(k==3&&pc(m)!=2))return false;
 }
 return true;
}
bool dfs(int left,int hi){
 if(!left)return true;
 int bv=-1,bm=0,bc=5;
 for(int u=0;u<26;u++)if(c[u]<0){
  int m=0;for(int a=0;a<=min(3,hi+1);a++)if(valid(u,a))m|=1<<a;
  int k=pc(m);if(!k)return false;
  if(k<bc){bv=u;bm=m;bc=k;if(k==1)break;}
 }
 for(;bm;bm&=bm-1){int a=__builtin_ctz((unsigned)bm);c[bv]=a;
  if(dfs(left-1,max(hi,a)))return true;}
 c[bv]=-1;return false;
}
void record(){
 if(step[w[12]][0]<d)return;
 for(int i=0;i<n;i++)inv[w[i]]=i;
 int a=stabilizer();if(!a)return;
 assert(1352%a==0);stab[a]++;
 for(int i=0;i<n;i++){A[i][2]=n+w[i];A[n+w[i]][2]=i;}
 int k=0;
 if(!aligned()){k=1;if(!onecycle()){
  fill(c,c+26,-1);c[0]=0;c[1]=1;k=2;
  if(!dfs(24,1)){k=3;printf("reject");for(int x:w)printf(" %d",x);puts("");}
  else assert(check());
 }}
 reps[k]++;label[k]+=1352/a;
}
void gen(int i,int rem){
 if(!rem){record();return;}
 for(int m=rem;m;m&=m-1){
  int t=__builtin_ctz((unsigned)m);
  if(step[w[i-1]][t]>=d){w[i]=t;gen(i+1,rem^(1<<t));}
 }
}
int main(){
 for(int i=0;i<n;i++)for(int j=0;j<n;j++){
  dif[i][j]=cyc(j-i);step[i][j]=min(dif[i][j],13-dif[i][j]);}
 for(int off:{0,n})for(int i=0;i<n;i++){
  A[off+i][0]=off+cyc(i-1);A[off+i][1]=off+cyc(i+1);}
 for(d=1;d<=6;d++){
  w[0]=0;w[1]=d;gen(2,8190^(1<<d));
  printf("through minimum circular step %d: %lld marked isotypes\n",d,
         reps[0]+reps[1]+reps[2]+reps[3]);fflush(stdout);
 }
 for(int i=0;i<4;i++)printf("method %d %lld %lld\n",i,reps[i],label[i]);
 for(int i=1;i<=1352;i++)if(stab[i])printf("stabilizer %d %lld\n",i,stab[i]);
}
'''
with TemporaryDirectory() as td:
    f=Path(td)/"cycles.cpp";f.write_text(src);exe=td+"/cycles"
    subprocess.run(["g++","-std=c++17","-O3",str(f),"-o",exe],check=True)
    r=subprocess.run([exe],text=True,capture_output=True,check=True,timeout=269)
print(r.stdout,flush=True)
rows=[list(map(int,l.split()[1:])) for l in r.stdout.splitlines() if l.startswith("method ")]
assert len(rows)==4 and sum(row[2] for row in rows)==factorial(13)

for line in r.stdout.splitlines():
    if not line.startswith("reject "):continue
    w=list(map(int,line.split()[1:]))
    G=nx.cycle_graph(13)
    nx.add_cycle(G,range(13,26))
    G.add_edges_from((i,13+j) for i,j in enumerate(w))
    e={p:i+1 for i,p in enumerate(combinations(range(26),2))}
    def eq(a,b):return e[tuple(sorted((a,b)))]
    cs=[[-eq(a,b)] for a,b in G.edges]
    for a,b,c in combinations(range(26),3):
        x,y,z=eq(a,b),eq(b,c),eq(a,c)
        cs.extend([[-x,-y,z],[-x,-z,y],[-y,-z,x]])
    for v in G:
        a,b,c=G[v];p=[eq(a,b),eq(b,c),eq(c,a)]
        cs.append(p);cs.extend([[-i,-j] for i,j in combinations(p,2)])
    with Solver(name="g4",bootstrap_with=cs) as S:
        if not S.solve():
            print("unrestrictedly impossible permutation:",w);continue
        M=set(S.get_model())
    c=[min([v]+[u for u in range(v) if eq(u,v) in M]) for v in range(26)]
    assert all(c[u]!=c[v] for u,v in G.edges)
    assert all(len({c[u] for u in G[v]})==2 for v in G)
    def x(v,i):return 1+4*v+i
    C=[]
    for v in range(26):
        C.append([x(v,i) for i in range(4)])
        C.extend([[-x(v,i),-x(v,j)] for i,j in combinations(range(4),2)])
        a,b,d=sorted(G[v])
        C.extend([[-x(a,i),-x(b,i),-x(d,i)] for i in range(4)])
        C.extend([[-x(a,i),-x(b,j),-x(d,k)] for i,j,k in permutations(range(4),3)])
    for a,b in sorted(tuple(sorted(e)) for e in G.edges):
        C.extend([[-x(a,i),-x(b,i)] for i in range(4)])
    with Solver(name="g4",bootstrap_with=C,with_proof=True) as S:
        assert not S.solve()
        print("COUNTEREXAMPLE:",nx.to_graph6_bytes(G,header=False).strip().decode(),
              "colours:",c,"four-colour DRUP:",S.get_proof(),flush=True)
    break
```
