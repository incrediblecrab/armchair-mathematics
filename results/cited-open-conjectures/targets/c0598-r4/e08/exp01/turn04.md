```python
from itertools import combinations
from collections import defaultdict
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess
import networkx as nx

# Census the corner-free cores first. A vertex a with N[a] contained in
# N[b] can be retracted onto b: a cop on the retract may shadow the
# projected robber, then capture the actual robber in at most one extra
# move (keep a cop on b if the robber is at a). Conversely, project cops
# onto the retract against a robber playing there.
src = r"""
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <iostream>
#include <vector>
using namespace std;
using A=array<int,16>;
int pc(int s){return __builtin_popcount(s);}
int ix(int s){return __builtin_ctz(s);}
int bit(int i){return 1<<i;}
void edge(A &a,int i,int j){a[i]|=bit(j);a[j]|=bit(i);}
void append(A &a,int n,int s){a[n]=0;for(int z=s;z;z&=z-1)edge(a,n,ix(z));}
bool path(const A&a,int u,int avail,int dep){
 int s=a[u]&avail;
 if(dep==5)return s!=0;
 for(int z=s;z;z&=z-1)if(path(a,ix(z),avail&~s,dep+1))return true;
 return false;
}
bool p6(const A&a,int n){
 for(int i=0;i<n;i++)if(path(a,i,(bit(n)-1)^bit(i),1))return true;
 return false;
}
int reach(const A&a,int s,int allow){
 for(;;){int t=s;for(int z=s;z;z&=z-1)t|=a[ix(z)]&allow;
 if(t==s)return s;s=t;}
}
int dil(const A&N,int s){int t=0;for(;s;s&=s-1)t|=N[ix(s)];return t;}
bool evades1(const A&a,int n,int R){
 A N{},W{},D{},V{};
 for(int i=0;i<n;i++){N[i]=a[i]|bit(i);W[i]=R&~N[i];if(!W[i])return false;}
 for(;;){
  for(int i=0;i<n;i++)D[i]=dil(N,W[i]);
  for(int i=0;i<n;i++){int w=W[i];for(int z=N[i];z&&w;z&=z-1)w&=D[ix(z)];
   if(!w)return false;V[i]=w;}
  if(V==W)return true;W=V;
 }
}
bool evades2(const A&a,int n){
 A N{};int W[16][16],D[16][16],F[16][16];
 for(int i=0;i<n;i++)N[i]=a[i]|bit(i);
 for(int i=0;i<n;i++)for(int j=0;j<n;j++)
  if(!(W[i][j]=(bit(n)-1)&~(N[i]|N[j])))return false;
 for(;;){
  for(int i=0;i<n;i++)for(int j=0;j<n;j++)D[i][j]=dil(N,W[i][j]);
  for(int i=0;i<n;i++)for(int j=0;j<n;j++){
   int w=bit(n)-1;for(int z=N[j];z&&w;z&=z-1)w&=D[i][ix(z)];F[i][j]=w;}
  bool change=false;
  for(int i=0;i<n;i++)for(int j=0;j<n;j++){
   int w=W[i][j];for(int z=N[i];z&&w;z&=z-1)w&=F[ix(z)][j];
   if(!w)return false;change|=w!=W[i][j];W[i][j]=w;
  }
  if(!change)return true;
 }
}
bool corner(const A&a,int n){
 for(int i=0;i<n;i++)for(int z=a[i];z;z&=z-1){
  int j=ix(z); if(!((a[i]|bit(i))&~(a[j]|bit(j))))return true;
 }
 return false;
}
int n,d,q,U,B,types[128],nt,flags[128][128],sel[8];
A K{};
vector<array<unsigned char,128>> autos;
long long mults, leaves, wins;
auto start=chrono::steady_clock::now();
void limit(){
 if(chrono::duration<double>(chrono::steady_clock::now()-start).count()>215){
  cout<<"LIMIT "<<n<<" "<<d<<" "<<mults<<" "<<leaves<<endl;exit(0);}
}
void complete(A a,int t){
 if(t==d){
  ++leaves;
  if(corner(a,n)||!evades2(a,n))return;
  ++wins;cout<<"G "<<n;
  for(int i=0;i<n;i++)cout<<" "<<(a[i]&(bit(i)-1));cout<<"\n";
  return;
 }
 int i=q+1+t,req=0,opt=0;
 for(int j=0;j<t;j++){
  int f=flags[sel[j]][sel[t]];
  if(f==2)req|=bit(q+1+j);
  else if(f==3)opt|=bit(q+1+j);
 }
 int base=sel[t]|bit(q)|req;
 if(pc(base)>d)return;
 for(int z=base;z;z&=z-1)if(pc(a[ix(z)])>=d)return;
 for(int z=opt;z;z&=z-1)if(pc(a[ix(z)])>=d)opt^=z&-z;
 for(int s=opt;;s=(s-1)&opt){
  if(pc(base|s)<=d){
   A g=a;append(g,i,base|s);
   if(!p6(g,i+1))complete(g,t+1);
  }
  if(!s)break;
 }
}
bool canonical(int t){
 int tmp[8];
 for(auto &p:autos){
  for(int i=0;i<t;i++)tmp[i]=p[sel[i]];
  sort(tmp,tmp+t);
  if(lexicographical_compare(tmp,tmp+t,sel,sel+t))return false;
 }
 return true;
}
void choose(int t,int first,A loads){
 if(t==d){
  ++mults;
  A g=K;
  for(int j=0;j<d;j++)append(g,q+1+j,sel[j]|bit(q));
  if(reach(g,bit(q),bit(n)-1)!=bit(n)-1)return;
  // Edges between gateways cannot break a containment between K vertices.
  for(int i=0;i<q;i++)for(int z=K[i];z;z&=z-1){
   int j=ix(z);if(!((g[i]|bit(i))&~(g[j]|bit(j))))return;
  }
  // With v parked and robber in B, adding edges between gateways
  // only gives the mobile cop more options.
  if(!evades1(g,n,B))return;
  complete(K,0);return;
 }
 for(int j=first;j<nt;j++){
  int m=types[j];bool ok=true;
  for(int l=0;l<t;l++)if(!flags[m][sel[l]]){ok=false;break;}
  if(!ok)continue;
  A l=loads;
  for(int z=m;z;z&=z-1)if(++l[ix(z)]>d){ok=false;break;}
  if(!ok)continue;
  sel[t]=m;if(canonical(t+1))choose(t+1,j,l);
 }
}
void census(const A&k){
 K=k;U=bit(q)-1;A loads{};
 for(int i=0;i<q;i++)if((loads[i]=pc(K[i]))>d)return;
 if(p6(K,q))return;
 B=0;
 for(int left=U;left;){
  int s=reach(K,left&-left,U);left^=s;
  if(pc(s)>=4&&evades1(K,q,s)){assert(!B);B=s;}
 }
 if(!B)return;
 nt=0;
 for(int m=1;m<=U;m++){
  // Zero-type vertices would be corners dominated by v.
  if(pc(m)>=d)continue;
  bool ok=true;for(int z=m;z;z&=z-1)if(loads[ix(z)]==d)ok=false;
  if(!ok)continue;
  A g=K;append(g,q+1,m|bit(q));
  if(p6(g,q+2)||((m&B)&&!evades1(g,q+2,B)))continue;
  types[nt++]=m;
 }
 for(int i=0;i<nt;i++)for(int j=0;j<=i;j++){
  int m=types[i],l=types[j],f=0;A a=K;
  append(a,q+1,m|bit(q));append(a,q+2,l|bit(q));
  if(!p6(a,q+3))f=1;
  edge(a,q+1,q+2);if(!p6(a,q+3))f|=2;
  flags[m][l]=flags[l][m]=f;
 }
 autos.clear();A p{};for(int i=0;i<q;i++)p[i]=i;
 while(next_permutation(p.begin(),p.begin()+q)){
  bool ok=true;
  for(int i=0;i<q&&ok;i++)for(int j=0;j<i;j++)
   if(((K[i]>>j)^(K[p[i]]>>p[j]))&1){ok=false;break;}
  if(!ok)continue;
  array<unsigned char,128> f{};for(int m=1;m<=U;m++)
   f[m]=f[m&(m-1)]|bit(p[ix(m)]);
  autos.push_back(f);
 }
 choose(0,0,loads);
}
int main(){
 vector<A> atlas[8];int h;
 while(cin>>h){A a{};for(int i=0;i<h;i++)cin>>a[i];atlas[h].push_back(a);}
 for(n=8;n<=11;n++)for(d=3;d<=n-5;d++){
  q=n-1-d;mults=leaves=wins=0;
  for(auto &k:atlas[q]){limit();census(k);}
  cout<<"DONE "<<n<<" "<<d<<" "<<mults<<" "<<leaves<<" "<<wins<<endl;
 }
}
"""
def graph(ms):
    G = nx.Graph()
    G.add_nodes_from(range(len(ms)))
    G.add_edges_from((i,j) for i,m in enumerate(ms) for j in range(i) if m>>j&1)
    return G

atlas = []
for g in nx.graph_atlas_g():
    if 4 <= len(g) <= 7:
        atlas.append(" ".join(map(str,[len(g)]+[sum(1<<j for j in g[i]) for i in g])))
reps = defaultdict(list)
seen = set()
with TemporaryDirectory() as td:
    path = Path(td)
    (path/"c.cc").write_text(src)
    subprocess.run(["c++","-std=c++17","-O3",str(path/"c.cc"),"-o",str(path/"c")],check=True)
    proc = subprocess.Popen([str(path/"c")],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True)
    proc.stdin.write("\n".join(atlas)+"\n")
    proc.stdin.close()
    for line in proc.stdout:
        a = line.split()
        if a[0] != "G":
            print(line.strip(),flush=True)
            continue
        ms = tuple(map(int,a[2:]))
        if ms in seen:
            continue
        seen.add(ms)
        G = graph(ms)
        key = (len(ms),tuple(sorted(v for _,v in G.degree())))
        if not any(nx.is_isomorphic(G,F) for F in reps[key]):
            reps[key].append(G)
            print("CORNER-FREE REPRESENTATIVE",ms,flush=True)
    assert proc.wait()==0
print("distinct corner-free cores by order:",
      {n:sum(len(L) for (h,k),L in reps.items() if h==n) for n in range(8,12)})
```
