```python
from pathlib import Path
import subprocess, tempfile, time

# Independent coverage check: generate *all* connected simple cubic K20, without
# the even-cycle insertion filter, then classify them and count their edge orbits.
src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <string>
#include <unordered_set>
#include <vector>
using namespace std;
using U=uint32_t;
using Z=uint64_t;
constexpr int N=22;
U b(int i){return U(1)<<i;}
int pc(U x){return __builtin_popcount(x);}
int lo(U x){return __builtin_ctz(x);}
#define EACH(i,x) for(U T##i=(x);T##i;T##i&=T##i-1)if(int i=lo(T##i);true)
struct G{
 int n=0;array<U,N>a{};
 void add(int i,int j){assert(i!=j && !(a[i]&b(j)));a[i]|=b(j);a[j]|=b(i);}
 void del(int i,int j){assert(a[i]&b(j));a[i]^=b(j);a[j]^=b(i);}
 int port()const{for(int i=0;i<n;i++)if(pc(a[i])==2)return i;abort();}
 vector<pair<int,int>> edges()const{vector<pair<int,int>> e;for(int i=0;i<n;i++)EACH(j,a[i]&~(b(i+1)-1))e.emplace_back(i,j);return e;}
};
using C=array<int,N>;
using S=array<Z,N>;
int rankit(S s,C& c,int n){
 for(int i=0;i<n;i++)s[i]=(s[i]<<5)|i;
 sort(s.begin(),s.begin()+n);
 int k=0;for(int i=0;i<n;i++){k+=i&&(s[i]>>5)!=(s[i-1]>>5);c[s[i]&31]=k;}return k+1;
}
struct UF{
 int par[N*N];
 UF(){iota(par,par+N*N,0);}
 int root(int i){while(i!=par[i]){par[i]=par[par[i]];i=par[i];}return i;}
 int id(int u,int v){return min(u,v)*N+max(u,v);}
 void perm(const G&g,const C&p){for(int i=0;i<g.n;i++)EACH(j,g.a[i]&~(b(i+1)-1)){
  int a=root(id(i,j)),c=root(id(p[i],p[j]));par[a]=c;}}
};
struct Canon{
 const G&g;UF*o;string best;C inv{};
 Canon(const G&h,UF*f=nullptr):g(h),o(f){
  C c{};S s{};for(int i=0;i<g.n;i++){U seen=b(i),layer=g.a[i];Z z=pc(layer);
   while(layer){z=32*z+pc(layer);seen|=layer;U t=0;EACH(j,layer)t|=g.a[j];layer=t&~seen;}s[i]=z;}
  int k=rankit(s,c,g.n);rec(c,k);
 }
 void rec(C c,int k){
  while(k<g.n){S s{};for(int i=0;i<g.n;i++){int t[3]{},h=0;EACH(j,g.a[i])t[h++]=1+c[j];
   if(t[0]>t[1])swap(t[0],t[1]);if(t[1]>t[2])swap(t[1],t[2]);if(t[0]>t[1])swap(t[0],t[1]);
   s[i]=((c[i]*32+t[0])*32+t[1])*32+t[2];}
   int m=rankit(s,c,g.n);if(m==k)break;k=m;
  }
  if(k==g.n){string s(3*k,'_');for(int i=0;i<k;i++){int h=3*c[i];EACH(j,g.a[i])s[h++]='A'+c[j];sort(s.begin()+3*c[i],s.begin()+h);}
   if(best.empty()||s<best){best=move(s);if(o)for(int i=0;i<k;i++)inv[c[i]]=i;}
   else if(o&&s==best){C p{};for(int i=0;i<k;i++)p[i]=inv[c[i]];o->perm(g,p);}return;}
  array<U,N> cell{};for(int i=0;i<g.n;i++)cell[c[i]]|=b(i);int h=-1;
  for(int j=0;j<k;j++)if(pc(cell[j])>1&&(h<0||pc(cell[j])<pc(cell[h])))h=j;
  U seen=0;EACH(v,cell[h]){bool twin=false;EACH(w,seen)if(!((g.a[v]^g.a[w])&~(b(v)|b(w)))){
   twin=true;if(o){C p{};iota(p.begin(),p.end(),0);swap(p[v],p[w]);o->perm(g,p);}break;}
   if(twin)continue;seen|=b(v);C d=c;for(int i=0;i<g.n;i++)d[i]+=(c[i]>h||(c[i]==h&&i!=v));rec(d,k+1);}
 }
};
G decode(const string&s){G g;g.n=s.size()/3;for(int i=0;i<g.n;i++)for(int j=0;j<3;j++){int k=s[3*i+j]-'A';if(k<g.n)g.a[i]|=b(k);}return g;}
G ins(G g,int x,int y){int p=g.n++;g.del(x,y);g.add(x,p);g.add(y,p);return g;}
bool red(const G&g,int i,int j){U a=g.a[i]^b(j),c=g.a[j]^b(i);return a!=c&&!(g.a[lo(a)]&(a&(a-1)))&&!(g.a[lo(c)]&(c&(c-1)));}
Z score(const G&g,int i,int j){U layer=b(i)|b(j),seen=layer;Z z=0;for(int k=0;k<8;k++){U t=0;EACH(v,layer)t|=g.a[v];layer=t&~seen;seen|=layer;z=32*z+pc(layer);if(!layer)return z<<(5*(7-k));}return z;}
bool keep(const G&g){int x=g.n-2,y=g.n-1;Z z=score(g,x,y);for(int i=0;i<g.n;i++)EACH(j,g.a[i]&~(b(i+1)-1))if(red(g,i,j)&&score(g,i,j)>z)return false;return true;}
vector<G>K[N],A[N];
template<class F> void gen(int n,F emit){
 if(n%2){
  for(const G&g:K[n-1])for(auto [u,v]:g.edges())emit(ins(g,u,v));
  for(G g:A[n-2]){int p=g.port(),x=lo(g.a[p]),y=lo(g.a[p]^b(x)),u=g.n++,v=g.n++;
   g.del(p,x);g.del(p,y);g.add(x,u);g.add(y,v);g.add(p,u);g.add(p,v);g.add(u,v);emit(g);}
  for(G g:A[n-4]){int p=g.port(),x=g.n++,y=g.n++,z=g.n++,t=g.n++;g.add(p,x);g.add(x,y);g.add(x,z);g.add(y,z);g.add(y,t);g.add(z,t);emit(g);}return;
 }
 if(n==4){G g;g.n=4;for(int i=0;i<4;i++)for(int j=0;j<i;j++)g.add(i,j);emit(g);return;}
 for(const G&g:K[n-2]){auto e=g.edges();for(int i=0;i<int(e.size());i++)for(int j=0;j<i;j++){
  G h=ins(g,e[i].first,e[i].second);h=ins(h,e[j].first,e[j].second);h.add(n-2,n-1);if(keep(h))emit(h);}}
 for(const G&g:K[n-4])for(auto [u,v]:g.edges()){G h=g;int x=h.n++,y=h.n++,p=h.n++,q=h.n++;
  h.del(u,v);h.add(u,x);h.add(v,y);h.add(x,p);h.add(x,q);h.add(y,p);h.add(y,q);h.add(p,q);emit(h);}
 for(int s=5;s<=n-s;s+=2)for(int i=0;i<int(A[s].size());i++)for(int j=(2*s==n?i:0);j<int(A[n-s].size());j++){
  G g=A[s][i];const G&h=A[n-s][j];g.n=n;for(int k=0;k<h.n;k++)g.a[s+k]=h.a[k]<<s;g.add(A[s][i].port(),s+h.port());emit(g);}
}
struct Bridges{
 const G&g;C time{},low{};int tick=0;bool any=false;
 Bridges(const G&h):g(h){dfs(0,-1);assert(tick==g.n);}
 void dfs(int v,int p){low[v]=time[v]=++tick;EACH(w,g.a[v])if(!time[w]){
   dfs(w,v);low[v]=min(low[v],low[w]);if(low[w]>time[v])any=true;
  }else if(w!=p)low[v]=min(low[v],time[w]);}
};
struct Edge3{
 const vector<pair<int,int>>& e;C used{};
 Edge3(const vector<pair<int,int>>& edges):e(edges){}
 bool solve(U left){if(!left)return true;int best=-1;U opts=0;
  EACH(i,left){auto [a,c]=e[i];U avail=7&~(used[a]|used[c]);if(!avail)return false;
   if(best<0||pc(avail)<pc(opts)){best=i;opts=avail;if(pc(opts)==1)break;}}
  auto [a,c]=e[best];EACH(k,opts){used[a]^=b(k);used[c]^=b(k);
   if(solve(left^b(best)))return true;used[a]^=b(k);used[c]^=b(k);}return false;
 }
 bool run(){U left=b(e.size())-1;int k=0;for(int i=0;i<int(e.size());i++)if(!e[i].first){
  used[0]|=b(k);used[e[i].second]|=b(k++);left^=b(i);}assert(k==3);return solve(left);}
};
int main(){
 long long totalA[22]{};
 for(int n=4;n<=20;n++){if(n==17||n==19)continue;
  unordered_set<string> names;gen(n,[&](const G&g){names.insert(Canon(g).best);});
  cout<<(n%2?"A":"K")<<n<<"="<<names.size()<<endl;
  if(n%2)totalA[n]=names.size();
  long long kg[3]{},eg[3]{};
  for(const auto&s:names){G g=decode(s);if(n<20)(n%2?A[n]:K[n]).push_back(g);
   if(n<16)continue;
   UF uf;Canon lab(g,&uf);assert(lab.best==s);auto e=g.edges();int group=0;
   if(n==20){group=Bridges(g).any?1:Edge3(e).run()?0:2;}
   ++kg[group];U count=0;for(auto [u,v]:e){int i=uf.id(u,v);count+=(uf.root(i)==i);}eg[group]+=count;
  }
  if(n>=16){totalA[n+1]=eg[0]+eg[1]+eg[2]+totalA[n-1]+totalA[n-3];
   cout<<"K"<<n<<" edge orbits "<<eg[0]+eg[1]+eg[2]<<"; all A"<<n+1<<" "<<totalA[n+1]<<endl;}
  if(n==20){const char* l[]={"3-edge-colorable","bridged","bridgeless-class-II"};
   for(int i=0;i<3;i++)cout<<l[i]<<" kernels "<<kg[i]<<" edge orbits "<<eg[i]<<endl;
   assert(kg[1]==12671 && kg[2]==1388 && eg[1]==272091 && eg[2]==28732);
   assert(names.size()==510489 && totalA[17]==83134 && totalA[19]==1059165);
  }
 }
}
'''
with tempfile.TemporaryDirectory(dir=".") as d:
    p = Path(d)
    (p/"whole.cpp").write_text(src)
    subprocess.run(["g++", "-std=c++17", "-O3", "-mpopcnt", "whole.cpp", "-o", "whole"], cwd=p, check=True)
    t = time.monotonic()
    subprocess.run(["./whole"], cwd=p, check=True)
    print("seconds", round(time.monotonic()-t, 2))
```
