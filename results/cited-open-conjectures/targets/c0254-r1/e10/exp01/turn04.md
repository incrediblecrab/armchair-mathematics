```python
from pathlib import Path
import tempfile, subprocess, base64, zlib

src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <string>
#include <vector>
using namespace std;
using U=unsigned;
const int N=24;
U b(int i){return 1u<<i;}
int pc(U x){return __builtin_popcount(x);}
int lo(U x){return __builtin_ctz(x);}
#define EACH(i,x) for(U Q##i=(x);Q##i;Q##i&=Q##i-1)if(int i=lo(Q##i);true)
struct G{
 int n=0;array<U,N>a{};
 void add(int i,int j){assert(i!=j && !(a[i]&b(j)));a[i]|=b(j);a[j]|=b(i);}
 void del(int i,int j){assert(a[i]&b(j));a[i]^=b(j);a[j]^=b(i);}
 vector<pair<int,int>> edges()const{vector<pair<int,int>> e;for(int i=0;i<n;i++)EACH(j,a[i]&~(b(i+1)-1))e.emplace_back(i,j);return e;}
 int port()const{for(int i=0;i<n;i++)if(pc(a[i])==2)return i;abort();}
};
G decode(string s){G g;g.n=s.size()/3;for(int i=0;i<g.n;i++)for(int j=0;j<3;j++){int h=s[3*i+j]-'A';if(h<N)g.a[i]|=b(h);}return g;}
using C=array<int,N>;
using Z=array<uint64_t,N>;
int ranks(int n,const Z& z,C& c){C ix{};iota(ix.begin(),ix.end(),0);sort(ix.begin(),ix.begin()+n,[&](int i,int j){return z[i]<z[j];});int k=0;for(int i=0;i<n;i++)c[ix[i]]=k+=(i>0&&z[ix[i]]!=z[ix[i-1]]);return k+1;}
struct Orb{
 int d[N*N];
 Orb(){iota(d,d+N*N,0);}
 int root(int i){return d[i]==i?i:d[i]=root(d[i]);}
 int id(int i,int j){return min(i,j)*N+max(i,j);}
 void link(int i,int j){i=root(i);j=root(j);d[max(i,j)]=min(i,j);}
 void perm(const G&g,const C&p){for(int i=0;i<g.n;i++)EACH(j,g.a[i]&~(b(i+1)-1))link(id(i,j),id(p[i],p[j]));}
};
struct Canon{
 const G&g;Orb*o;string best;C inv{};
 Canon(const G&h,Orb*r=nullptr):g(h),o(r){
  Z z{};C c{};for(int i=0;i<g.n;i++){U seen=b(i),layer=g.a[i];while(layer){z[i]=32*z[i]+pc(layer);seen|=layer;U t=0;EACH(j,layer)t|=g.a[j];layer=t&~seen;}z[i]=4*z[i]+pc(g.a[i]);}
  int k=ranks(g.n,z,c);rec(c,k);
 }
 void rec(C c,int k){
  Z z{};while(k<g.n){for(int i=0;i<g.n;i++){int t[3]{},h=0;EACH(j,g.a[i])t[h++]=1+c[j];if(t[0]>t[1])swap(t[0],t[1]);if(t[1]>t[2])swap(t[1],t[2]);if(t[0]>t[1])swap(t[0],t[1]);z[i]=(((c[i]*32+t[0])*32+t[1])*32+t[2]);}int m=ranks(g.n,z,c);if(k==m)break;k=m;}
  if(k==g.n){string s(3*k,'_');for(int i=0;i<k;i++){int h=3*c[i];EACH(j,g.a[i])s[h++]='A'+c[j];sort(s.begin()+3*c[i],s.begin()+h);}
   if(best.empty()||s<best){best=s;if(o)for(int i=0;i<k;i++)inv[c[i]]=i;}
   else if(o&&s==best){C p{};for(int i=0;i<k;i++)p[i]=inv[c[i]];o->perm(g,p);}return;}
  array<U,N> cell{};for(int i=0;i<g.n;i++)cell[c[i]]|=b(i);int h=-1;for(int i=0;i<k;i++)if(pc(cell[i])>1&&(h<0||pc(cell[i])<pc(cell[h])))h=i;
  U seen=0;EACH(v,cell[h]){bool skip=false;EACH(w,seen)if(!((g.a[v]^g.a[w])&~(b(v)|b(w)))){skip=true;if(o){C p{};iota(p.begin(),p.end(),0);swap(p[v],p[w]);o->perm(g,p);}break;}if(skip)continue;seen|=b(v);C d=c;for(int i=0;i<g.n;i++)d[i]+=(c[i]>h||(c[i]==h&&i!=v));rec(d,k+1);}
 }
};
vector<G> K[N],A[N];
G insert1(G g,int x,int y){int p=g.n++;g.del(x,y);g.add(x,p);g.add(y,p);return g;}
template<class F> void bridge(int n,F emit){
 for(int s=5;s<=n-s;s+=2)for(int i=0;i<int(A[s].size());i++)for(int j=(2*s==n?i:0);j<int(A[n-s].size());j++){G g=A[s][i];const G& h=A[n-s][j];g.n=n;for(int k=0;k<h.n;k++)g.a[s+k]=h.a[k]<<s;g.add(A[s][i].port(),s+h.port());emit(g);}
}
template<class F> void genA(int n,F emit){
 for(const G&g:K[n-1])for(auto [x,y]:g.edges())emit(insert1(g,x,y));
 for(G g:A[n-2]){int p=g.port(),x=lo(g.a[p]),y=lo(g.a[p]^b(x)),u=g.n++,v=g.n++;g.del(p,x);g.del(p,y);g.add(x,u);g.add(y,v);g.add(p,u);g.add(p,v);g.add(u,v);emit(g);}
 for(G g:A[n-4]){int p=g.port(),x=g.n++,y=g.n++,z=g.n++,t=g.n++;g.add(p,x);g.add(x,y);g.add(x,z);g.add(y,z);g.add(y,t);g.add(z,t);emit(g);}
}
bool red(const G&g,int i,int j){U a=g.a[i]^b(j),c=g.a[j]^b(i);return a!=c && !(g.a[lo(a)]&(a&(a-1))) && !(g.a[lo(c)]&(c&(c-1)));}
uint64_t score(const G&g,int i,int j){U layer=b(i)|b(j),seen=layer;uint64_t z=0;for(int k=0;k<8;k++){U t=0;EACH(v,layer)t|=g.a[v];layer=t&~seen;seen|=layer;z=32*z+pc(layer);if(!layer)return z<<(5*(7-k));}return z;}
bool keep(const G&g,int x,int y){auto z=score(g,x,y);for(int i=0;i<g.n;i++)EACH(j,g.a[i]&~(b(i+1)-1))if(red(g,i,j)&&score(g,i,j)>z)return false;return true;}
template<class F> void genK(int n,F emit,int shard=0,int mod=1){
 if(n==4){G g;g.n=4;for(int i=0;i<4;i++)for(int j=0;j<i;j++)g.add(i,j);emit(g);return;}
 for(int t=shard;t<int(K[n-2].size());t+=mod){const G&h=K[n-2][t];auto e=h.edges();for(int i=0;i<int(e.size());i++)for(int j=0;j<i;j++){auto [x,y]=e[i];auto [v,w]=e[j];G g=insert1(h,x,y);g=insert1(g,v,w);g.add(n-2,n-1);if(keep(g,n-2,n-1))emit(g);}}
 for(int t=shard;t<int(K[n-4].size());t+=mod){const G&h=K[n-4][t];for(auto [u,v]:h.edges()){G g=h;int x=g.n++,y=g.n++,p=g.n++,q=g.n++;g.del(u,v);g.add(u,x);g.add(v,y);g.add(x,p);g.add(x,q);g.add(y,p);g.add(y,q);g.add(p,q);emit(g);}}
 if(!shard)bridge(n,emit);
}
void low(int maxK,int maxA){
 for(int n=4;n<=max(maxK,maxA);n++){if(n%2?n>maxA:n>maxK)continue;set<string> names;auto save=[&](const G&g){names.insert(Canon(g).best);};if(n%2)genA(n,save);else genK(n,save);auto&v=n%2?A[n]:K[n];for(const auto&s:names)v.push_back(decode(s));cout<<(n%2?"A":"K")<<n<<"="<<v.size()<<" "<<flush;}
 cout<<endl;
}
struct NAE{
 U pairm[N][N]{},co[N]{},all;int n,nb;
 explicit NAE(const G&g):all(b(g.n)-1),n(g.n){for(int i=0;i<n;i++)EACH(j,g.a[i])EACH(k,g.a[i]&~(b(j+1)-1)){tr(i,j,k);tr(j,k,i);tr(k,i,j);}}
 void tr(int i,int j,int k){pairm[i][j]|=b(k);pairm[j][i]|=b(k);co[i]|=b(j);co[j]|=b(i);}
 U go(U B,U W,U x,U y){
  while(x||y){if((x&(y|W))||(y&B))return 0;bool black=x;U &pending=black?x:y,&opp=black?y:x,&cur=black?B:W;int i=lo(pending);pending&=pending-1;if(cur&b(i))continue;
   EACH(j,cur&co[i])opp|=pairm[i][j];cur|=b(i);if(pc(cur)>(black?nb:n-nb))return 0;opp&=~(black?W:B);}
  U r=all&~(B|W);if(!r)return B;
  if(pc(B)==nb)return go(B,W,0,r);
  if(pc(W)==n-nb)return go(B,W,r,0);
  int v=-1,hi=-1;EACH(i,r){int s=pc(co[i]&(B|W));if(s>hi){v=i;hi=s;}}
  U ans=go(B,W,b(v),0);return ans?ans:go(B,W,0,b(v));
 }
 U solve(int p,bool black,int d){nb=(n-1+d)/2+1;return go(0,0,b(n-1)|(black?b(p):0),black?0:b(p));}
};
long long bin4[4]{},ks=0,es=0;
void test(const G&g){
 Orb o;Canon lab(g,&o);int sum=0;array<int,N*N> size{};auto e=g.edges();for(auto [i,j]:e)size[o.root(o.id(i,j))]++;
 ++ks;for(auto [i,j]:e){int id=o.id(i,j);if(!size[id])continue;sum+=size[id];++es;
  G h=insert1(g,i,j);int p=g.n,parent=h.n++;h.add(p,parent);
  NAE f(h);int state=0;for(int s=0;s<2;s++){U mask=f.solve(p,s,-1);if(!mask)continue;
   assert((mask&b(parent))&&bool(mask&b(p))==bool(s)&&2*(pc(mask)-1)-(parent)==-1);
   for(int a=0;a<parent;a++)assert(pc(h.a[a]&(mask&b(a)?mask:~mask))<=1);state|=1<<s;}
  ++bin4[state];if(state==0){cout<<"NEITHER kernel "<<lab.best<<" raw ";for(auto [u,v]:e)cout<<u<<","<<v<<";";cout<<" port edge "<<i<<","<<j;
   for(int s=0;s<2;s++){cout<<(s?" S":" O");for(int d=-parent;d<=parent;d+=2)if(f.solve(p,s,d))cout<<","<<d;}cout<<endl;}
 }assert(sum==int(e.size()));
}
int main(){
 low(14,15);assert(K[14].size()==509&&A[15].size()==7618);
 set<string> names;bridge(20,[&](const G&g){names.insert(Canon(g).best);});cout<<"distinct bridged K20 "<<names.size()<<endl;
 for(const string&s:names)test(decode(s));cout<<"kernels "<<ks<<" edge orbits "<<es<<" [neither,L only,R only,both]";for(auto v:bin4)cout<<" "<<v;cout<<endl;
}
'''
print("Reusable standalone source (zlib/base85):", base64.b85encode(zlib.compress(src.encode(),9)).decode(), flush=True)
with tempfile.TemporaryDirectory(dir=".") as d:
    p=Path(d)
    (p/"a.cpp").write_text(src)
    subprocess.run(["g++","-std=c++17","-O3","-mpopcnt","a.cpp","-o","a"],cwd=p,check=True)
    subprocess.run(["./a"],cwd=p,check=True)
```
