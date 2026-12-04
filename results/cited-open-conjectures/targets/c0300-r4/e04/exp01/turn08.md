```python
import ctypes
import os
import shutil
import subprocess
import tempfile
import time
from pathlib import Path
import networkx as nx

start = time.monotonic()

# Recheck the first non-tight equality example without using an LP solver.
E = [(0,1),(0,2),(0,6),(1,3),(2,4),(2,5),(3,4),(3,5),
     (4,8),(6,7),(7,1),(8,9),(9,5)]
G = nx.Graph(E)
assert nx.check_planarity(G)[0] and nx.is_biconnected(G)
assert max(dict(G.degree()).values()) == 3 and not any(nx.triangles(G).values())
ind = {s for s in range(1024)
       if all(not ((s >> u & 1) and (s >> v & 1)) for u,v in E)}
weights = 0x33f
cover = [0x189,0xb1,0xb1,0x146,0x252,0x162,0x28c,0x28c]
marg = [sum(s >> v & 1 for s in cover) for v in range(10)]
assert set(cover) <= ind and min(marg) == 3
assert max(s.bit_count() for s in ind) == 4
assert weights.bit_count() == 8 and max((s & weights).bit_count() for s in ind) == 3
print("Order-10 equality certificate: alpha=4 W=8 M=3; cover counts", marg, flush=True)

# Recompute the entire k=20 suffix layer rather than depending on a saved
# kernel ordering. Also handle k=22 and k=24. The k<=18 prefix is complete.
src = r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cmath>
#include <cstdio>
#include <map>
#include <numeric>
#include <stdexcept>
#include <string>
#include <unordered_set>
#include <vector>
using namespace std;
using U=unsigned;using B=unsigned long long;using L=long long;
using A=array<U,24>;using V=array<int,24>;using F=array<int,3>;using Q=pair<L,L>;
using Clock=chrono::steady_clock;
Clock::time_point start,deadline;
constexpr int n=24;int k,ki;
L tested,folded,tight,cyclehits,petersen,simplexhits;map<Q,L> hist;
int bit(U a){return __builtin_ctz(a);}int pc(U a){return __builtin_popcount(a);}
void ck(){if(Clock::now()>deadline)throw runtime_error("time budget");}
double secs(){return chrono::duration<double>(Clock::now()-start).count();}
struct Tri{int m=0,h=0;array<F,24> f{};};
struct Rot{
 int next[14][14]{},prev[14][14]{},face[14][14]{},deg[14]{},head[14]{};
 Rot(const Tri& t){for(int i=0;i<t.h;++i)for(int j=0;j<3;++j){
  int a=t.f[i][j],b=t.f[i][(j+1)%3],c=t.f[i][(j+2)%3];
  next[a][b]=c;prev[a][c]=b;face[a][b]=i;head[a]=b;++deg[a];}}
};
string canonical(const Tri& t,const Rot& r,vector<V>* maps=nullptr){
 B top=0;vector<F> roots;int md=*max_element(r.deg,r.deg+t.m);
 for(int a=0;a<t.m;++a)if(r.deg[a]==md){int b=r.head[a];
  for(int z=0;z<md;++z,b=r.next[a][b])for(int rev=0;rev<=1;++rev){
   int v=b;B tag=0;for(int j=0;j<md;++j){tag=(tag<<4)|r.deg[v];v=rev?r.prev[a][v]:r.next[a][v];}
   if(tag>top){top=tag;roots.clear();}if(tag==top)roots.push_back({a,b,rev});}}
 string best;
 for(auto [root,first,rev]:roots){V lab,queue,from;lab.fill(-1);lab[root]=0;queue[0]=root;
  from[root]=first;int tail=1;string code;code.reserve(90);
  for(int h=0;h<tail;++h){int a=queue[h],b=from[a];code+=char(r.deg[a]);
   for(int j=0;j<r.deg[a];++j){if(lab[b]<0){lab[b]=tail;queue[tail++]=b;from[b]=a;}
    code+=char(lab[b]);b=rev?r.prev[a][b]:r.next[a][b];}}
  if(tail!=t.m)throw runtime_error("disconnected dual");
  if(best.empty()||code<best){best=code;if(maps)maps->clear();}
  if(maps&&code==best)maps->push_back(lab);
 }return best;
}
vector<Tri> layers[15];
void layer(int m){if(!layers[m].empty())return;
 if(m==4){Tri t;t.m=t.h=4;t.f[0]={0,1,2};t.f[1]={0,3,1};t.f[2]={1,3,2};
  t.f[3]={2,3,0};layers[4].push_back(t);return;}
 layer(m-1);unordered_set<string> seen;
 for(const Tri& t:layers[m-1]){ck();Rot r(t);
  for(int a=0;a<t.m;++a){int b=r.head[a];
   for(int z=0;z<r.deg[a];++z,b=r.next[a][b]){
    int rim[5]={a,b},u=b;U removed=0;
    for(int h=1;h<=3;++h){removed|=1u<<r.face[a][u];u=r.next[a][u];rim[h+1]=u;
     if(h>=r.deg[a])break;
     if((h==1&&(a>b||a>u))||(h==2&&a>rim[2]))continue;
     int d=h+2,c3=(d==3);bool ok=true;
     for(int v=0;v<t.m;++v){int dv=r.deg[v]+(v==a?2-h:0)+(v==b)+(v==u);
      if(dv<d){ok=false;break;}c3+=(dv==3);}
     if(!ok||(m==14&&c3))continue;
     Tri s;s.m=m;for(int j=0;j<t.h;++j)if(!(removed&(1u<<j)))s.f[s.h++]=t.f[j];
     for(int j=0;j<d;++j)s.f[s.h++]={rim[j],rim[(j+1)%d],m-1};
     if(s.h!=2*m-4)throw runtime_error("Euler face count");
     Rot rs(s);if(seen.insert(canonical(s,rs)).second)layers[m].push_back(s);
    }
   }
  }
 }
 const int expected[]={0,0,0,0,1,1,2,5,14,50,233,1249,7595,49566};
 if(m<=13&&int(layers[m].size())!=expected[m])throw runtime_error("dual census mismatch");
 if(m>=12){printf("DUAL m=%d count=%zu filter=%s seconds=%.1f\n",m,layers[m].size(),
  m==14?"min-degree-4":"none",secs());fflush(stdout);}
}
Q frac(L a,L b){L g=gcd(a,b);return {a/g,b/g};}
void bk(const A& co,U r,U p,U x,vector<U>& sets){
 if(!(p|x)){sets.push_back(r);return;}U c=p&~co[bit(p|x)];
 while(c){U b=c&-c;c^=b;U a=co[bit(b)];bk(co,r|b,p&a,x&a,sets);p^=b;x|=b;}}
L mwis(U s,const A& a,const vector<L>& w){
 if(!s)return 0;int v=bit(s);s&=s-1;return max(mwis(s,a,w),w[v]+mwis(s&~a[v],a,w));}
void edges(const A& a){for(int u=0;u<n;++u)for(int v=u+1;v<n;++v)
 if(a[u]&(1u<<v))printf(" %d-%d",u,v);puts("");fflush(stdout);}
bool scale(const vector<double>& a,vector<L>& z){
 for(int d=1;d<=10000;++d){z.clear();bool ok=true;for(double x:a){
  L h=llround(d*x);if(h<0||abs(d*x-h)>1e-6){ok=false;break;}z.push_back(h);}
  if(ok)return true;}return false;
}
struct Cert{Q q;vector<L>w,y;L M;};
bool lp(const vector<U>& ss,Cert& c,bool bland){
 int m=ss.size(),s=n+1;vector<double> tab((m+1)*s);auto row=[&](int i){return tab.data()+s*i;};
 vector<int> bas(m),col(n);iota(col.begin(),col.end(),0);
 for(int i=0;i<m;++i){bas[i]=n+i;row(i)[n]=1;for(U t=ss[i];t;t&=t-1)row(i)[bit(t)]=1;}
 auto o=row(m);fill(o,o+n,-1);
 for(int it=0;;++it){if(it>(bland?12000:180))return false;int j=-1;
  for(int z=0;z<n;++z)if(o[z]<-1e-9&&(j<0||(bland?col[z]<col[j]:o[z]<o[j]-1e-10)))j=z;
  if(j<0)break;int i=-1;double best=0;
  for(int z=0;z<m;++z){auto a=row(z);if(a[j]<=1e-9)continue;double h=a[n]/a[j];
   if(i<0||h<best-1e-9||(abs(h-best)<=1e-9&&bas[z]<bas[i])){best=h;i=z;}}
  if(i<0)return false;auto p=row(i);double div=p[j];p[j]=1;
  for(int z=0;z<=n;++z)p[z]/=div;
  for(int z=0;z<=m;++z)if(z!=i){auto a=row(z);double f=a[j];a[j]=0;if(abs(f)<1e-12)continue;
   for(int h=0;h<=n;++h)a[h]-=f*p[h];}swap(bas[i],col[j]);}
 vector<double>w(n),y(m);for(int i=0;i<m;++i)if(bas[i]<n)w[bas[i]]=row(i)[n];
 for(int j=0;j<n;++j)if(col[j]>=n)y[col[j]-n]=o[j];
 if(!scale(w,c.w)||!scale(y,c.y))return false;
 array<L,24> cov{};L M=0,T=0;for(int i=0;i<m;++i){L val=0;T+=c.y[i];
  for(U t=ss[i];t;t&=t-1){int v=bit(t);val+=c.w[v];cov[v]+=c.y[i];}M=max(M,val);}
 L H=*min_element(cov.begin(),cov.end());if(!M||!H)return false;c.q=frac(T,H);c.M=M;
 return c.q==frac(accumulate(c.w.begin(),c.w.end(),0LL),M);
}
U pairmask[10],pairid[32],pairnb[1024];
void init_pairs(){int h=0;for(U s=0;s<32;++s)if(pc(s)==2){pairid[s]=h;pairmask[h++]=s;}
 for(U s=1;s<1024;++s){int i=bit(s);U ok=pairnb[s&(s-1)];for(int j=0;j<10;++j)
  if(!(pairmask[i]&pairmask[j]))ok|=1u<<j;pairnb[s]=ok;}}
struct Maps{
 const A& a;int g,lim;bool pairs;U palette;
 U nb(U s){return pairs?pairnb[s]:(((s<<1)&palette)|(s>>(g-1))|(s>>1)|((s&1)<<(g-1)));}
 bool dfs(A& d,U q){if(--lim<0)return false;
  while(q){int v=bit(q);q&=q-1;U ok=nb(d[v]);for(U t=a[v];t;t&=t-1){
   int u=bit(t);U h=d[u]&ok;if(!h)return false;if(h!=d[u]){d[u]=h;q|=1u<<u;}}}
  int j=-1,b=100;for(int v=0;v<n;++v){int h=pc(d[v]);if(h>1&&h<b){b=h;j=v;}}
  if(j<0)return true;for(U t=d[j];t&&lim>=0;t&=t-1){A z=d;z[j]=t&-t;
   if(dfs(z,1u<<j)){d=z;return true;}}return false;}
 bool cert(const V& cyc){A d;d.fill(palette);U fix=0;
  for(int i=0;i<g;++i){int u=cyc[i];if((fix&(1u<<u))||!(a[u]&(1u<<cyc[(i+1)%g])))
    throw runtime_error("cycle certificate");fix|=1u<<u;
   d[u]=1u<<(pairs?pairid[(1u<<i)|(1u<<((i+2)%5))]:i);}
  if(!dfs(d,fix))return false;
  A sets{};for(int v=0;v<n;++v){if(pc(d[v])!=1)throw runtime_error("bad image");
   int c=bit(d[v]);
   if(pairs){for(U t=pairmask[c];t;t&=t-1)sets[bit(t)]|=1u<<v;}
   else for(int h=0;h<g/2;++h)sets[(c+2*h)%g]|=1u<<v;}
  V count{};for(int i=0;i<g;++i)for(U t=sets[i];t;t&=t-1){
   int v=bit(t);if(sets[i]&a[v])throw runtime_error("non-independent lift");++count[v];}
  for(int v=0;v<n;++v)if(count[v]!=g/2)throw runtime_error("wrong marginal");return true;}
};
Q easy(const A& a){V dep,par,queue,cyc;dep.fill(-1);dep[0]=0;queue[0]=0;int h=0,t=1,x=-1,y=-1;
 while(h<t){int v=queue[h++];for(U z=a[v];z;z&=z-1){int u=bit(z);
  if(dep[u]<0){dep[u]=dep[v]+1;par[u]=v;queue[t++]=u;}else if(x<0&&dep[u]==dep[v]){x=u;y=v;}}}
 if(t!=n)throw runtime_error("disconnected");if(x<0){++cyclehits;return {2,1};}
 V rev;int l=0,r=0;while(x!=y){cyc[l++]=x;rev[r++]=y;x=par[x];y=par[y];}
 cyc[l++]=x;while(r)cyc[l++]=rev[--r];
 if(l>5)for(int v=0;v<n&&l>5;++v){U s=0;for(U z=a[v];z;z&=z-1)s|=a[bit(z)];s&=~(1u<<v);
  for(U z=s;z;z&=z-1){int u=bit(z);U b=a[u]&s;if(!b)continue;int j=bit(b);
   cyc={v,bit(a[v]&a[u]),u,j,bit(a[v]&a[j])};l=5;break;}}
 if(l<5||!(l&1))throw runtime_error("odd cycle");Maps c{a,l,128,false,(1u<<l)-1};
 if(c.cert(cyc)){++cyclehits;return {l,l/2};}
 if(l==5){Maps p{a,5,96,true,1023};if(p.cert(cyc)){++petersen;return {5,2};}}
 return {0,1};
}
void test(const A& a){U full=(1u<<n)-1;A co{};
 for(int v=0;v<n;++v){if(pc(a[v])!=(v<k?3:2))throw runtime_error("degree");
  for(U t=a[v];t;t&=t-1)if(a[v]&a[bit(t)])throw runtime_error("triangle");co[v]=full^(a[v]|(1u<<v));}
 for(int v=k;v<n;++v){int x=bit(a[v]),y=bit(a[v]&(a[v]-1));
  if((a[x]&a[y])!=(1u<<v)){++folded;return;}}
 Q q=easy(a);if(!q.first){++simplexhits;vector<U> ss;bk(co,0,full,0,ss);int alpha=0;
  for(U s:ss)alpha=max(alpha,pc(s));if(8*alpha<3*n){
   if(mwis(full,a,vector<L>(n,1))!=alpha)throw runtime_error("alpha mismatch");
   printf("INDEPENDENCE WITNESS alpha=%d edges",alpha);edges(a);throw runtime_error("witness");}
  if(8*alpha==3*n)++tight;Cert c;
  if(!lp(ss,c,false)&&!lp(ss,c,true)){printf("UNCERTIFIED edges");edges(a);throw runtime_error("LP unresolved");}
  for(int i=0;i<int(ss.size());++i)if(c.y[i])for(U t=ss[i];t;t&=t-1)
   if(ss[i]&a[bit(t)])throw runtime_error("non-independent LP cover");
  q=c.q;if(3*q.first>8*q.second){L W=accumulate(c.w.begin(),c.w.end(),0LL),M=mwis(full,a,c.w);
   if(M!=c.M||8*M>=3*W)throw runtime_error("separator mismatch");
   printf("WITNESS n=%d alpha=%d q=%lld/%lld M=%lld W=%lld w=",n,alpha,q.first,q.second,M,W);
   for(L z:c.w)printf("%lld,",z);printf(" edges");edges(a);throw runtime_error("witness");}}
 ++tested;++hist[q];
}
struct Exp{
 const Tri& t;Rot r;int m=0,ng=0;F group[14]{};B rest;
 int u[36]{},v[36]{},p[36]{},q[36]{},ix[14][14]{};
 B sameface[36]{},far[36]{};vector<array<int,36>> perms;
 Exp(const Tri& t):t(t),r(t){
  for(int i=0;i<t.m;++i)ng+=r.deg[i]==3;if(2*ng>n-k)return;ng=0;
  for(int a=0;a<t.m;++a){int b=r.head[a];for(int j=0;j<r.deg[a];++j,b=r.next[a][b]){
   if(a>=b)continue;u[m]=a;v[m]=b;p[m]=r.face[a][b];q[m]=r.face[b][a];ix[a][b]=ix[b][a]=m++;}}
  rest=(1ull<<m)-1;
  for(int a=0;a<t.m;++a)if(r.deg[a]==3){int b=r.head[a];for(int h=0;h<3;++h,b=r.next[a][b]){
   int i=ix[a][b];if(!(rest&(1ull<<i)))throw runtime_error("overlapping triangles");
   group[ng][h]=i;rest^=1ull<<i;}++ng;}
  if(n==k){emit(0,0);return;}
  for(int i=0;i<m;++i)for(int j=0;j<m;++j)if(i!=j){
   if(u[i]!=u[j]&&u[i]!=v[j]&&v[i]!=u[j]&&v[i]!=v[j])continue;sameface[i]|=1ull<<j;
   if(p[i]!=p[j]&&p[i]!=q[j]&&q[i]!=p[j]&&q[i]!=q[j])far[i]|=1ull<<j;}
  vector<V> maps;canonical(t,r,&maps);if(maps.empty())throw runtime_error("empty maps");
  V inv;for(int a=0;a<t.m;++a)inv[maps[0][a]]=a;
  for(int z=1;z<int(maps.size());++z){array<int,36> g{};
   for(int i=0;i<m;++i)g[i]=ix[inv[maps[z][u[i]]]][inv[maps[z][v[i]]]];perms.push_back(g);}
  tri(0,n-k,0,0);
 }
 bool allowed(int i,int h,B one,B two){return !(sameface[i]&two)&&!((h==2?sameface[i]:far[i])&one);}
 void tri(int j,int left,B one,B two){
  if(left<2*(ng-j)||left>3*(ng-j)+__builtin_popcountll(rest))return;
  if(j==ng){others(rest,left,one,two);return;}
  F a=group[j];for(int h:a)if(allowed(h,2,one,two))tri(j+1,left-2,one,two|(1ull<<h));
  for(int mask:{3,5,6,7}){B z=one;bool ok=true;for(int l=0;l<3;++l)if(mask&(1<<l)){
   int i=a[l];if(!allowed(i,1,z,two)){ok=false;break;}z|=1ull<<i;}
   if(ok)tri(j+1,left-pc(mask),z,two);}
 }
 void others(B avail,int left,B one,B two){if(!left){emit(one,two);return;}if(left<0)return;
  while(__builtin_popcountll(avail)>=left){int i=__builtin_ctzll(avail);avail&=avail-1;
   if(allowed(i,1,one,two))others(avail&~far[i],left-1,one|(1ull<<i),two);}}
 void emit(B one,B two){
  for(const auto& g:perms){B a=0,b=0;for(B s=one;s;s&=s-1)a|=1ull<<g[__builtin_ctzll(s)];
   if(a<one)return;if(a>one)continue;for(B s=two;s;s&=s-1)b|=1ull<<g[__builtin_ctzll(s)];
   if(b<two)return;}
  A adj{};int next=k;auto add=[&](int a,int b){if(a==b||(adj[a]&(1u<<b)))
   throw runtime_error("not simple");adj[a]|=1u<<b;adj[b]|=1u<<a;};
  for(int i=0;i<m;++i){int a=p[i],h=((one>>i)&1)+2*((two>>i)&1);
   for(int s=0;s<h;++s){add(a,next);a=next++;}add(a,q[i]);}
  if(next!=n)throw runtime_error("order");test(adj);}
};
void status(const char* type){
 printf("%s n=24 k=%d next_kernel=%d tested=%lld tight_included=%lld folded=%lld cycle=%lld five_two=%lld simplex=%lld sec=%.1f hist=",
 type,k,ki,tested,tight,folded,cyclehits,petersen,simplexhits,secs());
 for(auto [q,z]:hist)printf("%lld/%lld:%lld ",q.first,q.second,z);puts("");fflush(stdout);}
extern "C" int run(int seconds){
 start=Clock::now();deadline=start+chrono::seconds(seconds);init_pairs();
 try{for(k=20;k<=24;k+=2){auto m=2+k/2;ki=0;tested=tight=folded=cyclehits=petersen=simplexhits=0;hist.clear();
   layer(m);for(const auto& t:layers[m]){if(!(ki%8))ck();Exp ex(t);++ki;}
   if(tested!=cyclehits+petersen+simplexhits)throw runtime_error("accounting");
   status("FINISHED-K");}
  puts("EXHAUSTED order-24 minimal-candidate suffix k=20,22,24");fflush(stdout);
 }catch(const exception& e){printf("STOP %s\n",e.what());status("PARTIAL");return 1;}return 0;
}
'''
with tempfile.TemporaryDirectory(prefix="ht24_") as tmp:
    path = Path(tmp)
    (path/"suffix.cpp").write_text(src)
    subprocess.run([shutil.which("g++") or "clang++", "-std=c++17", "-O3",
                    "-shared", "-fPIC", str(path/"suffix.cpp"), "-o", str(path/"suffix.so")],
                   check=True)
    lib = ctypes.CDLL(os.fspath(path/"suffix.so"))
    lib.run.argtypes = [ctypes.c_int]
    lib.run(max(1, int(284 - (time.monotonic()-start))))
```
