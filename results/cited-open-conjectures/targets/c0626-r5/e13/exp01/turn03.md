```python
from pathlib import Path
import tempfile, subprocess, zlib, base64, struct
from collections import Counter

src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <queue>
#include <unordered_map>
#include <vector>
using namespace std;
using B=vector<int>;
using U=uint8_t;
const int N=2187,P[]={1,3,9,27,81,243,729,2187};
uint16_t A[N][N],M[N]; U T[N][7],W[N],W1[N],W2[N];
void init(){
 for(int y=0;y<N;y++) A[0][y]=y;
 for(int x=0;x<N;x++){
  for(int j=0;j<7;j++){
   int u=T[x][j]=x/P[j]%3;
   M[x]+=(3-u)%3*P[j];W[x]+=u;W1[x]+=(u==1);W2[x]+=(u==2);
  }
  if(x)for(int y=0;y<N;y++) A[x][y]=3*A[x/3][y/3]+(x%3+y%3)%3;
 }
}
uint64_t mix(uint64_t a){
 a+=0x9e3779b97f4a7c15ULL;a=(a^(a>>30))*0xbf58476d1ce4e5b9ULL;
 a=(a^(a>>27))*0x94d049bb133111ebULL;return a^(a>>31);
}
struct Obj{
 vector<U> c; B s;
 Obj(const B& b):c(P[b.size()]){
  for(int i=0;i<(int)b.size();i++) c[P[i]]++;
  for(int j=0;j<7;j++){int x=0;for(int i=0;i<(int)b.size();i++)x+=P[i]*T[b[i]][j];c[x]++;}
  for(int i=1;i<(int)c.size();i++)if(c[i])s.push_back(i);
 }
 vector<U> templ(){
  B span={0};vector<U> in(c.size());in[0]=1;
  while(span.size()<c.size()){
   int score=-1000,z=-1;
   for(int a:s)if(!in[a]){
    int v=0;for(int b:s)v-=c[a]==c[b]&&c[M[a]]==c[M[b]];
    for(int b:span)v+=20*(c[A[a][b]]+c[A[M[a]][b]]);
    if(v>score){score=v;z=a;}
   }
   assert(z>=0);int n=span.size();
   for(int a:{z,(int)M[z]})for(int j=0;j<n;j++){
    int u=A[a][span[j]];in[u]=1;span.push_back(u);
   }
  }
  vector<U> t;for(int x:span)t.push_back(c[x]);return t;
 }
 bool iso(const vector<U>&t,int n,int* im){
  if(n==(int)t.size())return true;
  for(int z:s){
   if(t[n]!=c[z]||t[2*n]!=c[M[z]]||find(im,im+n,z)!=im+n)continue;
   bool ok=true;
   for(int j=0;j<n;j++){
    int a=im[n+j]=A[z][im[j]],b=im[2*n+j]=A[M[z]][im[j]];
    if(t[n+j]!=c[a]||t[2*n+j]!=c[b]){ok=false;break;}
   }
   if(ok&&iso(t,3*n,im))return true;
  }
  return false;
 }
};
vector<B> step(const vector<B>& old,int d){
 vector<B> out;vector<vector<U>> templates;unordered_map<uint64_t,B> buckets;
 int n=P[d-1];
 for(auto& b:old){
  B rhs(n),ord(n);iota(ord.begin(),ord.end(),0);
  stable_sort(ord.begin(),ord.end(),[](int a,int b){return W[a]>W[b];});
  for(int x=1;x<n;x++){int j=0;while(!T[x][j])j++;rhs[x]=A[b[j]][rhs[x-P[j]]];}
  int prev[7];for(int j=0;j<7;j++){
   prev[j]=-1;for(int k=0;k<j;k++){
    bool eq=true;for(int z:b)if(T[z][j]!=T[z][k])eq=false;
    if(eq)prev[j]=k;
   }
  }
  for(int v=0;v<N;v++){
   bool ok=true;
   for(int j=0;j<7;j++)if(prev[j]>=0&&T[v][j]<T[v][prev[j]]){ok=false;break;}
   if(!ok)continue;
   for(int x:ord){
    int a=W[x]+1+W[A[v][rhs[x]]],c=W[x]+2+W[A[M[v]][rhs[x]]];
    if(a==14||a==15||c==14||c==15){ok=false;break;}
   }
   if(!ok)continue;
   uint64_t sig=0;
   for(int t=0;t<3;t++)for(int x=0;x<n;x++){
    int u=A[t==0?0:t==1?v:M[v]][rhs[x]];
    sig+=mix(32*(W1[x]+(t==1)+W1[u])+W2[x]+(t==2)+W2[u]);
   }
   B nb=b;nb.push_back(v);Obj o(nb);int im[729]={};auto& ids=buckets[sig];
   bool seen=false;for(int i:ids)if(o.c[0]==templates[i][0]&&o.iso(templates[i],1,im)){seen=true;break;}
   if(!seen){ids.push_back(out.size());out.push_back(nb);templates.push_back(o.templ());}
  }
 }
 return out;
}
struct Search{
 B h;int r,L;U good[N]{},pairv[N]{};
 B verts,chosen;vector<vector<U>> adj;int sums[64]{};
 long long checks=0; int core=0,depth=0;bool stopped=false,found=false;
 Search(const B& cols,int rank):h(cols),r(rank),L(P[r]){
  vector<unsigned> m(L),v(L);
  for(int x=0;x<L;x++)m[x]=1u<<W[x];
  for(int x:h)pairv[x]=1;
  for(int i=r;i<11;i++){
   int a=h[i];for(int x=0;x<L;x++)v[x]=m[x]|(m[A[x][M[a]]]<<1)|(m[A[x][a]]<<2);
   v.swap(m);
  }
  for(int x=0;x<N;x++)for(int j=0;j<=6;j++)
   if(x>=L||!(m[M[x]]&(3u<<(14-j))))good[x]|=1u<<j;
  assert(good[0]&1);
 }
 bool dfs(const B& cand,int k){
  depth=max(depth,k);if(k==6){found=true;return true;}
  for(int i=0;i+6-k<=(int)cand.size();i++){
   int u=cand[i],x=verts[u]; bool ok=true;
   if(++checks>2000000){stopped=true;return true;}
   for(int y:chosen){
    int z=M[A[x][y]];
    if(find(chosen.begin(),chosen.end(),z)!=chosen.end()){ok=false;break;}
   }
   if(!ok)continue;
   int n=1<<k;
   for(int j=0;j<n;j++){
    int s=sums[n+j]=A[sums[j]][x];
    if(!(good[s]&(1u<<(1+__builtin_popcount((unsigned)j))))){ok=false;break;}
   }
   if(!ok)continue;
   B next;
   for(int j=i+1;j<(int)cand.size();j++)if(adj[u][cand[j]])next.push_back(cand[j]);
   if((int)next.size()<5-k)continue;
   chosen.push_back(x);if(dfs(next,k+1))return true;chosen.pop_back();
  }
  return false;
 }
 void insp(){
  for(int x=1;x<L;x++)if((good[x]&2)&&!pairv[M[x]])verts.push_back(x);
  int n=verts.size();if(n<6)return;
  adj.resize(n,vector<U>(n));B deg(n);queue<int>q;
  for(int i=0;i<n;i++)for(int j=0;j<i;j++){
   int s=A[verts[i]][verts[j]];
   if(s&&!pairv[M[s]]&&(good[s]&4)){adj[i][j]=adj[j][i]=1;deg[i]++;deg[j]++;}
  }
  vector<U> dead(n);
  for(int i=0;i<n;i++)if(deg[i]<5){dead[i]=1;q.push(i);}
  while(!q.empty()){
   int i=q.front();q.pop();
   for(int j=0;j<n;j++)if(adj[i][j]&&!dead[j]&&--deg[j]<5){dead[j]=1;q.push(j);}
  }
  B c;for(int i=0;i<n;i++)if(!dead[i])c.push_back(i);
  sort(c.begin(),c.end(),[&](int a,int b){return deg[a]==deg[b]?a<b:deg[a]<deg[b];});
  core=c.size();if(core)dfs(c,0);
 }
 long long verify(){
  vector<array<long long,16>> f(N);
  f[0][0]=1;B seq;
  for(int x:h){seq.push_back(x);seq.push_back(x);}
  seq.push_back(0);seq.insert(seq.end(),chosen.begin(),chosen.end());assert(seq.size()==29);
  for(int x:seq)for(int j=15;j>0;j--)for(int s=0;s<N;s++)f[s][j]+=f[A[s][M[x]]][j-1];
  return f[0][15];
 }
};
int main(){
 init();vector<B> parents(1);
 ofstream rem("remainder");int expected[]={1,21,374,3705,4413,637,22};
 for(int d=1;d<=6;d++){
  parents=step(parents,d);cout<<"d="<<d<<" catalog="<<parents.size()<<endl;
  assert((int)parents.size()==expected[d]);if(d<4)continue;
  int r=11-d,n=0,cores=0,hits=0,stops=0,mx=0; long long ch=0;
  map<int,int> depths;map<int,int> ah;
  for(auto& b:parents){
   int del=7-r;B keep,h;for(int j=0;j<7;j++){
    bool empty=true;for(int x:b)if(T[x][j])empty=false;
    if(empty&&del)del--;else keep.push_back(j);
   }
   if(del)continue;
   for(int i=0;i<r;i++)h.push_back(P[i]);
   for(int x:b){int u=0;for(int i=0;i<r;i++)u+=P[i]*T[x][keep[i]];h.push_back(M[u]);}
   Search s(h,r);s.insp();n++;cores+=(s.core>0);hits+=s.found;stops+=s.stopped;
   mx=max(mx,s.core);ch+=s.checks;depths[s.depth]++;
   bool hyper=all_of(h.begin(),h.end(),[](int x){return W[x]%3==1;});ah[hyper]++;
   if(r<7||s.stopped){rem<<r;for(int i=r;i<11;i++)rem<<" "<<h[i];rem<<"\n";}
   if(s.found){
    auto f=s.verify();cout<<"HIT rank="<<r<<" pairs";
    for(int x:h)cout<<" "<<x;cout<<" singles 0";for(int x:s.chosen)cout<<" "<<x;
    cout<<" F="<<f<<endl;assert(!f);return 0;
   }
  }
  cout<<"r="<<r<<" pair_classes="<<n<<" in_span_nonempty_cores="<<cores
      <<" maxcore="<<mx<<" in_span_checks="<<ch<<" stopped="<<stops<<" hits="<<hits
      <<" affine_hyperplane="<<ah[1]<<" depths:";
  for(auto [k,v]:depths)cout<<" "<<k<<":"<<v;cout<<endl;
 }
}
'''
with tempfile.TemporaryDirectory() as t:
    w = Path(t)
    (w/"s.cpp").write_text(src)
    subprocess.run(["g++","-O3","-std=c++17","s.cpp","-o","s"],cwd=w,check=True)
    subprocess.run(["./s"],cwd=w,check=True,timeout=255)
    rows = [list(map(int,l.split())) for l in (w/"remainder").read_text().splitlines()]
    for r in (7,6,5):
        a = [b[1:] for b in rows if b[0]==r]
        if a:
            data = b"".join(struct.pack("<"+"H"*(11-r),*b) for b in a)
            print("REMAINING",r,len(a),base64.b85encode(zlib.compress(data,9)).decode())
```
