```python
from pathlib import Path
import tempfile, subprocess, time, zlib, base64
src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdio>
#include <cstdlib>
#include <map>
#include <set>
#include <vector>
using namespace std;
using A=array<unsigned,16>;
using E=pair<int,int>;
int pc(unsigned m){return __builtin_popcount(m);}
int lo(unsigned m){return __builtin_ctz(m);}
#define EACH(i,m) for(unsigned _##i=(m),i; _##i && ((i=lo(_##i)),1);_##i&=_##i-1)
struct G {
 int n=0; A a{};
 void flip(int u,int v){a[u]^=1u<<v;a[v]^=1u<<u;}
 vector<E> edges()const{vector<E>e; for(int u=0;u<n;u++) EACH(v,a[u]) if(u<(int)v)e.emplace_back(u,v);return e;}
 int split(int u,int v){int x=n++;flip(u,v);flip(u,x);flip(v,x);return x;}
 unsigned expand(unsigned m)const{unsigned y=m;EACH(i,m)y|=a[i];return y;}
};
struct DS{
 array<int,256>d; void init(){for(int i=0;i<256;i++)d[i]=i;}
 int root(int i){return d[i]==i?i:d[i]=root(d[i]);}
 void join(int i,int j){i=root(i);j=root(j);d[max(i,j)]=min(i,j);}
};
struct Canon{
 const G&g; bool aut; bool have=false; A best{},lab{}; DS d; int diam=0;
 void dfs(A c,int k){
  for(int j=0;j<k;j++){
   unsigned t=c[j];
   for(int i=0;i<k;i++)if(c[i]&(c[i]-1)){
    unsigned part[4]={};EACH(v,c[i])part[pc(g.a[v]&t)]|=1u<<v;
    int ct=0;for(auto m:part)ct+=m!=0;
    if(ct<=1)continue;
    for(int q=k-1;q>i;q--)c[q+ct-1]=c[q];
    int h=i;for(auto m:part)if(m)c[h++]=m;
    // Restart refinement so no split cell is skipped.
    dfs(c,k+ct-1);return;
   }
  }
  if(k==g.n){
   A p{},inv{},s{};for(int i=0;i<k;i++)inv[p[i]=lo(c[i])]=i;
   for(int i=0;i<k;i++)EACH(j,g.a[p[i]])s[i]|=1u<<inv[j];
   if(!have||s<best){best=s;lab=p;have=true;if(aut)d.init();}
   else if(aut&&s==best){for(int i=0;i<k;i++)EACH(j,s[i])d.join(16*lab[i]+lab[j],16*p[i]+p[j]);}
   return;
  }
  int j=-1;for(int i=0;i<k;i++)if(pc(c[i])>1&&(j<0||pc(c[i])<pc(c[j])))j=i;
  A t=c;for(int i=k;i>j+1;i--)t[i]=c[i-1];
  EACH(v,c[j]){t[j]=1u<<v;t[j+1]=c[j]^t[j];dfs(t,k+1);}
 }
 Canon(const G&gg,bool au=false):g(gg),aut(au){
  // Partition by distance-layer sizes, isomorphism-invariant before refinement.
  map<vector<int>,unsigned> groups;
  for(int i=0;i<g.n;i++){unsigned x=1u<<i;vector<int> sig;
   while(true){auto y=g.expand(x);if(y==x)break;sig.push_back(pc(y^x));x=y;}
   diam=max(diam,(int)sig.size());groups[sig]|=1u<<i;
  }
  A c{};int k=0;for(auto &p:groups)c[k++]=p.second;dfs(c,k);
 }
};
int main(int argc,char**argv){
 int top=argc>1?atoi(argv[1]):16;
 vector<set<A>> db(17);G k4;k4.n=4;for(int i=0;i<4;i++)k4.a[i]=15^(1u<<i);db[4].insert(k4.a);
 for(int n=4;n<=top;n+=2){
  if(n>4){
   auto keep=[&](G h){assert(h.n==n);db[n].insert(Canon(h).best);};
   for(auto a:db[n-2]){G g{n-2,a};auto e=g.edges();
    for(int i=0;i<(int)e.size();i++)for(int j=0;j<i;j++){
     G h=g;auto [u,v]=e[i];auto [r,s]=e[j];int x=h.split(u,v),y=h.split(r,s);h.flip(x,y);keep(h);
    }
   }
   for(auto a:db[n-4]){G g{n-4,a};for(auto [u,v]:g.edges()){
    G h=g;int x=h.n;h.n+=4;h.flip(u,v);h.flip(u,x);h.flip(v,x+3);
    for(int i=0;i<4;i++)for(int j=0;j<i;j++)if(i-j!=3)h.flip(x+i,x+j);keep(h);
   }}
   if(n>=10)for(auto a:db[n-6]){G g{n-6,a};for(auto [u,v]:g.edges()){
    G h=g;int t=h.split(u,v),x=h.n;h.n+=4;
    for(int i=0;i<4;i++)for(int j=0;j<i;j++)h.flip(x+i,x+j);
    int r=h.split(x,x+1);h.flip(r,t);keep(h);
   }}
  }
  int large=0,allarc=0,oriented=0,edgeorb=0;
  for(auto a:db[n]){
   G g{n,a};Canon c(g,true);if(c.diam<4)continue;large++;
   vector<E> arcs;
   for(auto [u,v]:g.edges()){
    G h=g;h.flip(u,v);unsigned m=1u<<u;while(h.expand(m)!=m)m=h.expand(m);
    if(!(m>>v&1))continue;allarc+=2;
    int p=c.d.root(16*u+v),q=c.d.root(16*v+u);
    if(16*u+v==min(p,q)||16*v+u==min(p,q))edgeorb++;
    if(16*u+v==p)arcs.emplace_back(u,v);
    if(16*v+u==q)arcs.emplace_back(v,u);
   }
   oriented+=arcs.size();
   printf("%d",n);for(int i=0;i<n;i++)printf(" %u",a[i]);printf(" %zu",arcs.size());
   for(auto [u,v]:arcs)printf(" %d",16*u+v);puts("");
  }
  fprintf(stderr,"%d bases %zu large %d nonbridge_arcs %d edge_orbits %d arc_orbits %d\n",n,db[n].size(),large,allarc,edgeorb,oriented);
 }
}
'''
with tempfile.TemporaryDirectory() as d:
    p=Path(d)
    (p/"gen.cpp").write_text(src)
    subprocess.run(["g++","-std=c++17","-O3","-o",str(p/"gen"),str(p/"gen.cpp")],check=True)
    t=time.monotonic()
    with (p/"g").open("w") as f:
        r=subprocess.run([str(p/"gen")],stdout=f,stderr=subprocess.PIPE,check=True)
    print(r.stderr.decode(), "seconds",round(time.monotonic()-t,2))
print("GEN_B85",base64.b85encode(zlib.compress(src.encode(),9)).decode())
```
