```python
import shutil, subprocess, tempfile
from pathlib import Path

src=r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdio>
#include <map>
#include <vector>
using namespace std;
using M=unsigned;
int pc(M m){return __builtin_popcount(m);}
#define EACH(i,m) for(M _##i=(m),i;_##i&&((i=__builtin_ctz(_##i)),true);_##i&=_##i-1)
struct Graph{
 int n=0; M a[17]={};
 void edge(int x,int y){a[x]|=1u<<y;a[y]|=1u<<x;}
 void add(M t){int i=n++;EACH(j,t)edge(i,j);}
 bool path(int i,M av,int l)const{
  M s=a[i]&av;if(l==1)return s;
  EACH(j,s)if(path(j,av&~a[i],l-1))return true;
  return false;
 }
 bool p6()const{
  for(int i=0;i<n;i++)if(path(i,((1u<<n)-1)^(1u<<i),5))return true;
  return false;
 }
};
// One fixed guard covers the opposite petals and the shared neighbor, if any.
// The other two cops start together at the root on this side. Leaving the
// cycle through an unguarded petal is treated as an immediate robber win.
bool entry(const Graph&q,int c){
 M C=(1u<<c)-1,N[17],W[17][17],Z[17][17],U[17][17],ok[1<<7]={};
 int n=q.n,root=n-1;
 M P=((1u<<root)-1)&~C;
 for(int i=0;i<n;i++)N[i]=q.a[i]|1u<<i;
 for(M s=0;s<(1u<<(root-c));s++)
  for(int r=0;r<c;r++)if(!(q.a[r]&P&~(s<<c)))ok[s]|=1u<<r;
 M erosion[64]={};
 for(M w=0;w<=C;w++)for(int r=0;r<c;r++)if(!(N[r]&C&~w))erosion[w]|=1u<<r;
 for(int i=0;i<n;i++)for(int j=0;j<n;j++)W[i][j]=(N[i]|N[j])&C;
 for(;;){
  if(W[root][root]==C)return true;
  for(int i=0;i<n;i++)for(int j=0;j<n;j++)
   Z[i][j]=erosion[W[i][j]]&ok[((N[i]|N[j])&P)>>c];
  for(int i=0;i<n;i++)for(int j=0;j<n;j++){
   M z=0;EACH(k,N[i])z|=Z[k][j];U[i][j]=z;
  }
  bool ch=false;
  for(int i=0;i<n;i++)for(int j=i;j<n;j++){
   M z=W[i][j];EACH(k,N[j])z|=U[i][k];
   if(z!=W[i][j])ch=true;
   W[i][j]=W[j][i]=z;
  }
  if(!ch)return false;
 }
}
struct Scan{
 Graph d;int c,np,cap;M C;vector<M> ts;
 int rel[64][64]={},tr[12][64]={},de[8]={};
 M x[8]={};int ds[8]={};
 long long nodes=0,raw=0,orbits=0,surv=0;map<int,long long> byactive;
 vector<vector<int>> saved;
 void go(int n,int lo){
  nodes++;
  if(n==np){
   raw++;
   int freq[64]={};for(int i=0;i<np;i++)freq[x[i]]++;
   for(int f=1;f<2*c;f++){
    for(unsigned t=0;t<=C;t++){
     // tr permutes the masks; compare multiplicity vectors lexicographically.
     int a=freq[t],b=freq[tr[f][t]];if(a!=b){if(a<b)return;break;}
    }
   }
   orbits++;
   Graph q=d;
   for(int j=0;j<n;j++){M m=x[j];for(int i=0;i<j;i++)if(rel[x[i]][x[j]]==2)m|=1u<<(c+i);q.add(m);}
   q.add(((1u<<n)-1)<<c);
   // Other edges among petals may be optional. Omitting them makes this
   // restricted game harder for the cops, not easier.
   if(entry(q,c))return;
   surv++;int a=0;for(int j=0;j<n;j++)a+=x[j]!=0;byactive[a]++;
   if(saved.size()<4)saved.emplace_back(x,x+n);
   return;
  }
  for(int j=lo;j<(int)ts.size();j++){
   M m=ts[j];int deg=1+pc(m);bool ok=true;
   EACH(v,m)if(de[v]+1+2>unsigned(cap))ok=false;
   for(int i=0;i<n;i++){int b=rel[x[i]][m];if(!b)ok=false;if(b==2){deg++;if(ds[i]==cap)ok=false;}}
   if(!ok||deg>cap)continue;
   x[n]=m;ds[n]=deg;EACH(v,m)de[v]++;
   for(int i=0;i<n;i++)ds[i]+=rel[x[i]][m]==2;
   go(n+1,j);
   for(int i=0;i<n;i++)ds[i]-=rel[x[i]][m]==2;
   EACH(v,m)de[v]--;
  }
 }
 void run(int l,int p,int k){
  c=l;C=(1u<<c)-1;np=p;cap=k;d.n=c;
  for(int i=0;i<c;i++)d.edge(i,(i+1)%c);
  for(M m=0;m<C;m++){ // A full footprint already wins with both roots fixed.
   if(pc(m)+1>cap)continue;
   Graph q=d;q.add(m);q.add(1u<<c);if(!q.p6())ts.push_back(m);
  }
  for(M t:ts)for(M u:ts)for(int e=0;e<2;e++){
   Graph q=d;q.add(t);q.add(u|(e<<c));q.add(3u<<c);
   if(!q.p6())rel[t][u]|=1<<e;
  }
  for(int f=0;f<2*c;f++)for(M t=0;t<=C;t++)EACH(j,t)
   tr[f][t]|=1<<((f%c+(f<c?int(j):c-int(j)))%c);
  go(0,0);
  printf("C%d side(petals=%d,cap=%d) masks=%zu multisets=%lld dihedral-orbits=%lld entrance-survivors=%lld; by #active:",c,p,k,ts.size(),raw,orbits,surv);
  for(auto [i,z]:byactive)printf(" %d:%lld",i,z);
  printf("; first survivors:");
  for(auto&v:saved){printf(" [");for(int x:v)printf(" %d",x);printf(" ]");}puts("");fflush(stdout);
 }
};
int main(){
 for(int c:{4,5,6})for(auto v:{array<int,2>{6,6},array<int,2>{6,7},array<int,2>{7,7}})
  Scan().run(c,v[0],v[1]);
}
'''
with tempfile.TemporaryDirectory() as td:
    p=Path(td)
    (p/"s.cpp").write_text(src)
    subprocess.run([shutil.which("g++") or "clang++","-O3","-std=c++17","s.cpp","-o","s"],cwd=p,check=True)
    try:
        subprocess.run(["./s"],cwd=p,check=True,timeout=269)
    except subprocess.TimeoutExpired:
        print("Time limit; only the fully printed rows are exhaustive.")
```
