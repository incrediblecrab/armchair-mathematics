```python
import itertools as it
import shutil
import subprocess
import tempfile
from pathlib import Path
import numpy as np

# Every triple of an avoiding W must pass the marked-triple sieve.
# Expand the surviving S8 representatives into a 3-uniform hypergraph.
# A completion must be a 14-clique, not just an extension of one good triple.
src=r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <vector>
constexpr int Q=2187;
using V=std::vector<int>;using Tri=std::array<int,3>;
int ad[Q][Q],ng[Q],v[Q][8],full[Q],ord[Q],pos[Q],pw[8],u[8],X[14];
uint32_t eqm[Q],iv[Q];bool vertex[Q],ub[Q];
uint8_t H[15][15][Q];std::vector<Tri> good;
int lb[15][8],steps;long long ntrip,ncard,ndir,vis[15],sizepass[15],linkpass[15],terminal;
long long c2[Q],c3[Q+1];std::vector<uint64_t> graph;
inline long long key(int x,int y,int z){
 if(x>y)std::swap(x,y);if(y>z)std::swap(y,z);if(x>y)std::swap(x,y);
 return c3[z]+c2[y]+x;
}
inline bool edge(int a,int b,int c){
 auto k=key(a,b,c);return (graph[k>>6]>>(k&63))&1;
}
bool diffclique(V P,int n,const bool* D){
 if(!n)return true;if(++steps>15000)return true;
 while((int)P.size()>=n){
  int x=P.back();P.pop_back();V R;
  for(int y:P)if(y!=ng[x]&&D[ad[ng[x]][y]])R.push_back(y);
  if(diffclique(R,n-1,D))return true;
 }return false;
}
void test(){
 ++ntrip;bool D[Q];std::fill(D,D+Q,true);D[0]=false;
 std::array<V,4> layers;
 for(int k=0;k<4;k++){
  int j=5-k;for(int a=0;a<Q;a++)if(H[3][j][a])layers[k].push_back(a);
  if((int)layers[k].size()<lb[11][j])return;
 }++ncard;
 for(int k=0;k<4;k++){
  auto& A=layers[k];if(A.size()>500)continue;
  int ct[Q]={};for(int a:A){auto row=ad[ng[a]];for(int b:A)++ct[row[b]];}
  int cnt=0;for(int a=1;a<Q;a++){D[a]&=ct[a]>=lb[9][4-k];cnt+=D[a];}
  if(cnt<10)return;
 }++ndir;
 V A;for(int a=1;a<Q;a++)if(D[a])A.push_back(a);
 steps=0;if(A.size()>300||diffclique(A,10,D))good.push_back({X[0],X[1],X[2]});
}
inline void push(int n,int x,int lo,int hi){
 for(int j=lo;j<=hi;j++){
  auto a=H[n][j],b=H[n][j+1],c=H[n+1][j];auto row=ad[x];
  for(int t=0;t<Q;t++)c[t]=a[t]&b[row[t]];
 }
}
void triples(int n,int start,uint32_t equal,bool used){
 for(int i=start;i<Q;i++){
  int x=ord[i];if(!vertex[x]||(used&&ub[x])||(equal&iv[x])||!H[n][1][x])continue;
  bool ok=true;for(int j=0;j<n;j++){
   int y=ng[ad[x][X[j]]];if(ub[y])ok=false;
   for(int k=0;k<j;k++)if(y==X[k])ok=false;
  }
  if(!ok)continue;X[n]=x;push(n,x,n==2?2:1,7-n);
  if(n==2)test();else triples(n+1,i+1,equal&eqm[x],used||ub[x]);
 }
}
void expand(){
 graph.resize((c3[Q]+63)/64);int p[8]={0,1,2,3,4,5,6,7},img[Q];
 bool needed[Q]={};for(auto t:good)for(int a:t)needed[a]=true;
 V labels;for(int x=0;x<Q;x++)if(needed[x])labels.push_back(x);
 do{
  for(int x:labels){int s=0;for(int j=6;j>=0;j--)s=3*s+v[x][p[j]];img[x]=s;}
  for(auto t:good){
   auto k=key(img[t[0]],img[t[1]],img[t[2]]);
   graph[k>>6]|=1ULL<<(k&63);
  }
 }while(std::next_permutation(p,p+8));
 long long count=0;for(auto a:graph)count+=__builtin_popcountll(a);
 printf("expanded feasible triples %lld\n",count);fflush(stdout);
}
bool done=false;
void certify(int a,int b,int c){
 X[11]=a;X[12]=b;X[13]=c;long long F[16][Q]={};F[0][0]=1;
 int T[30],n=0;for(int i:u){T[n++]=i;T[n++]=i;}for(int x:X)T[n++]=x;
 int total=0;for(int x:T)total=ad[total][x];if(total)__builtin_abort();
 for(int i=0;i<30;i++){
  int x=T[i];if(i==29){printf("length-29 certificate %lld terms:",F[15][0]);for(int j=0;j<29;j++)printf(" %d",T[j]);puts("");}
  for(int j=15;j>0;j--)for(int s=0;s<Q;s++)F[j][s]+=F[j-1][ad[ng[x]][s]];
 }
 printf("length-30 certificate %lld\n",F[15][0]);fflush(stdout);
 if(F[15][0])__builtin_abort();done=true;
}
void dfs(int n,const V& A,uint32_t equal){
 int m=14-n;++vis[n];if((int)A.size()<m)return;
 for(int j=1;j<=m/2;j++){
  int ct=0;for(int s=0;s<Q;s++)ct+=H[n][j][s];
  if(ct<lb[m][j])return;
 }++sizepass[n];
 // A proper coloring of the common link gives an upper bound on the
 // number of further vertices. Store just the induced adjacency lists.
 int N=A.size();std::vector<V> nb(N);V degree(N),idx(N);
 for(int i=0;i<N;i++)for(int j=0;j<i;j++){
  bool ok=true;for(int k=0;k<n;k++)if(!edge(X[k],A[i],A[j])){ok=false;break;}
  if(ok){nb[i].push_back(j);nb[j].push_back(i);degree[i]++;degree[j]++;}
 }
 for(int i=0;i<N;i++)idx[i]=i;
 std::sort(idx.begin(),idx.end(),[&](int a,int b){return degree[a]>degree[b];});
 V color(N,-1),stamp(N+1,-1);int colors=0;
 for(int i:idx){
  if(degree[i]<m-1)break;
  for(int y:nb[i])if(color[y]>=0)stamp[color[y]]=i;
  int c=0;while(stamp[c]==i)c++;color[i]=c;colors=std::max(colors,c+1);
 }
 if(colors<m)return;++linkpass[n];
 if(n==11){
  ++terminal;int t=0;for(int x:u)t=ad[t][ng[x]];for(int j=0;j<11;j++)t=ad[t][X[j]];
  for(int i=0;i<N;i++)for(int j:nb[i])if(j>i){
   int z=ng[ad[t][ad[A[i]][A[j]]]];
   if(pos[z]<=pos[A[j]]||!H[n][1][z])continue;
   if(std::find(A.begin()+j+1,A.end(),z)==A.end())continue;
   if(!edge(A[i],A[j],z))continue;
   bool ok=true;for(int k=0;k<n;k++)if(!edge(X[k],A[i],z)||!edge(X[k],A[j],z))ok=false;
   if(ok){certify(A[i],A[j],z);return;}
  }return;
 }
 for(int i=0;i<N&&!done;i++){
  int x=A[i];if(color[i]<0||(equal&iv[x]))continue;
  V B;for(int j:nb[i])if(j>i&&color[j]>=0)B.push_back(A[j]);
  if((int)B.size()<m-1)continue;
  push(n,x,1,m-1);B.erase(std::remove_if(B.begin(),B.end(),[&](int y){return !H[n+1][1][y];}),B.end());
  X[n]=x;dfs(n+1,B,equal&eqm[x]);
 }
}
int main(){
 for(auto& row:lb)for(int& x:row)if(scanf("%d",&x)!=1)return 2;
 int p=1;for(int k=0;k<8;k++,p*=3)pw[k]=p;
 for(int x=0;x<Q;x++){
  int t=x,s=0;for(int j=0;j<7;j++){v[x][j]=t%3;t/=3;s+=v[x][j];}
  v[x][7]=(22-s)%3;full[x]=x+Q*v[x][7];ord[x]=x;c2[x]=1LL*x*(x-1)/2;
  int h=0;for(int j=1;j<8;j++)for(int k=0;k<j;k++,h++){
   if(v[x][j]==v[x][k])eqm[x]|=1u<<h;if(v[x][j]>v[x][k])iv[x]|=1u<<h;
  }
 }
 for(int i=0;i<=Q;i++)c3[i]=1LL*i*(i-1)*(i-2)/6;
 std::sort(ord,ord+Q,[](int a,int b){return full[a]<full[b];});
 for(int i=0;i<Q;i++)pos[ord[i]]=i;
 for(int x=0;x<Q;x++)for(int y=0;y<Q;y++){
  int s=0;for(int j=6;j>=0;j--)s=3*s+(v[x][j]+v[y][j])%3;ad[x][y]=s;
 }
 for(int x=0;x<Q;x++)ng[x]=ad[x][x];
 for(int i=0;i<7;i++)u[i]=pw[i];u[7]=0;for(int x:u)ub[x]=true;
 std::fill(vertex,vertex+Q,true);for(int x:u)for(int y:u)if(x!=y)vertex[ng[ad[x][y]]]=false;
 for(int j=0;j<=14;j++)for(int s=0;s<Q;s++){
  int w=0,t=0;for(int k=0;k<7;k++){int a=v[s][k];w+=(3-a)%3;t+=a;}
  w+=(30-j+t)%3;H[0][j][s]=(w!=15-j);
 }
 triples(0,0,~0u,false);
 printf("rank-seven triple sieve %lld %lld %lld %zu\n",ntrip,ncard,ndir,good.size());fflush(stdout);
 if(good.size()!=1504)return 3;
 expand();
 for(auto t:good){
  uint32_t eq=~0u;
  for(int i=0;i<3;i++){X[i]=t[i];push(i,t[i],1,13-i);eq&=eqm[t[i]];}
  V A;
  for(int i=pos[t[2]]+1;i<Q;i++){
   int x=ord[i];if(H[3][1][x]&&edge(t[0],t[1],x)&&edge(t[0],t[2],x)&&edge(t[1],t[2],x))A.push_back(x);
  }
  dfs(3,A,eq);if(done)break;
 }
 for(int j=3;j<=11;j++)printf("depth %d reached %lld cardinality pass %lld common-link coloring pass %lld\n",j,vis[j],sizepass[j],linkpass[j]);
 printf("exact triple-completion loops %lld hit %d\n",terminal,int(done));
}
'''
lb=np.zeros((15,8),dtype=int)
for m,row in {3:[1,3],4:[1,4,4],5:[1,5,5],6:[1,6,6,6],7:[1,7,9,9],
              8:[1,8,9,9,9],9:[1,9,9,9,9],10:[1,10,18,18,18,18],
              11:[1,11,19,25,27,27]}.items():
    lb[m,:len(row)]=row
with tempfile.TemporaryDirectory() as td:
    path=Path(td)/"cliques.cpp";exe=Path(td)/"cliques"
    path.write_text(src)
    subprocess.run([shutil.which("g++") or "clang++","-O3","-std=c++17",str(path),"-o",str(exe)],check=True)
    subprocess.run([str(exe)],input=" ".join(map(str,lb.ravel())),text=True,check=True)
```
