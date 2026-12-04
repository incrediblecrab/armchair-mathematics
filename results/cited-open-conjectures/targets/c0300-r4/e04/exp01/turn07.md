```python
import ctypes
import os
import shutil
import subprocess
import tempfile
import time
from pathlib import Path

start = time.monotonic()

# For a nontrivial two-edge cut in the cubic kernel, each expanded shore
# contains >=3 vertices: it contains >=2 cubic vertices, impossible on a
# two-vertex shore of a simple graph with just two edges leaving it.
# Complete each shore by a length-three path between its two terminals.
# This is planar (use the other shore's path), triangle-free, subcubic,
# and smaller. In its 8-unit fractional palette, terminal colors intersect
# in at most 2: the two disjoint internal 3-sets lie outside the intersection.
# Check exact Hall inequalities for coupling the terminal membership masks
# across the cut, requiring disjoint masks. Their counts are affine in
# intersections p,q, so checking the four corners proves the entire rectangle.
for p in (0, 2):
    for q in (0, 2):
        a = (2+p, 3-p, 3-p, p)
        b = (2+q, 3-q, 3-q, q)
        for family in range(16):
            rows = [i for i in range(4) if family >> i & 1]
            cols = [j for j in range(4) if any(i & j == 0 for i in rows)]
            assert sum(a[i] for i in rows) <= sum(b[j] for j in cols)
print("Two-edge-cut extension: all 64 exact Hall inequalities passed.", flush=True)

# Thus a smallest counterexample has a 3-edge-connected cubic kernel or
# the two-vertex theta kernel. The latter expands to at most eight vertices.
# A 3-edge-connected cubic kernel on >=4 vertices is simple and 3-connected.
# Its dual is a simple sphere triangulation of order k/2+2.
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
using U=unsigned; using B=unsigned long long; using L=long long;
using V=array<int,24>; using A=array<U,24>; using F=array<int,3>;
using Q=pair<L,L>; using Clock=chrono::steady_clock;
Clock::time_point start,deadline;
int lo,hi,n,k,ki;L tested,tight,easycount,folded;map<Q,L> hist;
void ck(){if(Clock::now()>deadline)throw runtime_error("time budget");}
int bit(U s){return __builtin_ctz(s);} int pc(U s){return __builtin_popcount(s);}
double sec(){return chrono::duration<double>(Clock::now()-start).count();}
struct Tri{int m=0,h=0;array<F,24> f{};};
struct Rot{
 int next[14][14]{},prev[14][14]{},fid[14][14]{},deg[14]{},head[14]{};
 Rot(const Tri& t){for(int i=0;i<t.h;++i)for(int j=0;j<3;++j){
  int a=t.f[i][j],b=t.f[i][(j+1)%3],c=t.f[i][(j+2)%3];
  next[a][b]=c;prev[a][c]=b;fid[a][b]=i;head[a]=b;++deg[a];}}
};
string canonical(const Tri& t,const Rot& r,vector<V>* maps=nullptr){
 B top=0;vector<F> roots;
 int maxd=*max_element(r.deg,r.deg+t.m);
 for(int a=0;a<t.m;++a)if(r.deg[a]==maxd){
  int b=r.head[a];for(int it=0;it<maxd;++it,b=r.next[a][b])for(int rev=0;rev<2;++rev){
   B tag=0;int u=b;for(int z=0;z<maxd;++z){
    tag=(tag<<4)|r.deg[u];u=rev?r.prev[a][u]:r.next[a][u];}
   if(tag>top){top=tag;roots.clear();}if(tag==top)roots.push_back({a,b,rev});}}
 string best;
 for(auto [root,first,rev]:roots){V lab,queue,from;lab.fill(-1);lab[root]=0;
  queue[0]=root;from[root]=first;int tail=1;string code;code.reserve(90);
  for(int h=0;h<tail;++h){int a=queue[h],b=from[a];code+=char(r.deg[a]);
   for(int j=0;j<r.deg[a];++j){if(lab[b]<0){lab[b]=tail;queue[tail++]=b;from[b]=a;}
    code+=char(lab[b]);b=rev?r.prev[a][b]:r.next[a][b];}}
  if(tail!=t.m)throw runtime_error("disconnected triangulation");
  if(best.empty()||code<best){best=code;if(maps)maps->clear();}
  if(maps&&code==best)maps->push_back(lab);
 }return best;
}
vector<Tri> layers[15];
void make_layer(int m){
 if(!layers[m].empty())return;
 if(m==4){Tri t;t.m=t.h=4;t.f[0]={0,1,2};t.f[1]={0,3,1};
  t.f[2]={1,3,2};t.f[3]={2,3,0};layers[4].push_back(t);return;}
 make_layer(m-1);unordered_set<string> seen;
 // A kernel of order 24 needs zero triangles. Removing a degree-four
 // vertex from its dual and adding a diagonal creates at most two
 // degree-three vertices; removal of degree five creates none below four.
 // Order 22 itself needs at most one triangle (each costs >=2 subdivisions).
 int cap=m==14?0:(m==13?2:14);
 for(const Tri& t:layers[m-1]){ck();Rot r(t);
  for(int a=0;a<t.m;++a){int b=r.head[a];
   for(int z=0;z<r.deg[a];++z,b=r.next[a][b]){
    int rim[5]={a,b};U removed=0;int u=b;
    for(int h=1;h<=3;++h){removed|=1u<<r.fid[a][u];u=r.next[a][u];rim[h+1]=u;
     if(h>=r.deg[a])break;
     if(h==1&&(a>b||a>u))continue;
     if(h==2&&a>rim[2])continue;
     int d=h+2,c3=(d==3);bool ok=true;
     for(int v=0;v<t.m;++v){int dv=r.deg[v]+(v==a?2-h:0)+(v==b)+(v==u);
      if(dv<d){ok=false;break;}c3+=(dv==3);}
     if(!ok||c3>cap)continue;
     Tri s;s.m=m;for(int i=0;i<t.h;++i)if(!(removed&(1u<<i)))s.f[s.h++]=t.f[i];
     for(int i=0;i<d;++i)s.f[s.h++]={rim[i],rim[(i+1)%d],m-1};
     if(s.h!=2*m-4)throw runtime_error("bad face count");
     Rot rot(s);if(seen.insert(canonical(s,rot)).second)layers[m].push_back(s);
    }
   }
  }
 }
 // Completeness: delete a minimum-degree vertex d=3,4,5. In its boundary
 // polygon at most d-3 exterior chords exist. For d=4 or 5 some boundary
 // vertex meets none of them, so filling the hole by its fan is simple.
 // The inverse deletes h=d-2 consecutive fan faces as above.
 int known[]={0,0,0,0,1,1,2,5,14,50,233,1249,7595};
 if(m<=12&&int(layers[m].size())!=known[m])throw runtime_error("triangulation census mismatch");
 printf("DUAL m=%d k=%d cap3=%d kernels=%zu sec=%.1f\n",m,2*m-4,cap,layers[m].size(),sec());fflush(stdout);
}
Q frac(L a,L b){L g=gcd(a,b);return {a/g,b/g};}
void bk(const A& co,U s,U p,U x,vector<U>& out){
 if(!(p|x)){out.push_back(s);return;}U c=p&~co[bit(p|x)];
 while(c){U b=c&-c;c^=b;U a=co[bit(b)];bk(co,s|b,p&a,x&a,out);p^=b;x|=b;}}
bool scale(const vector<double>& a,vector<L>& z){
 for(int d=1;d<=10000;++d){z.clear();bool ok=true;
  for(double x:a){L h=llround(x*d);if(h<0||abs(x*d-h)>1e-6){ok=false;break;}z.push_back(h);}
  if(ok)return true;}return false;
}
struct Cert{Q q;vector<L>w,y;L M;};
bool lp(const vector<U>& ss,Cert& c,bool bland){
 int m=ss.size(),s=n+1;vector<double> tab((m+1)*s);
 auto row=[&](int i){return tab.data()+s*i;};vector<int>Bv(m),C(n);iota(C.begin(),C.end(),0);
 for(int i=0;i<m;++i){Bv[i]=n+i;row(i)[n]=1;for(U a=ss[i];a;a&=a-1)row(i)[bit(a)]=1;}
 auto o=row(m);fill(o,o+n,-1);
 for(int it=0;;++it){if(it>(bland?12000:180))return false;int j=-1;
  for(int z=0;z<n;++z)if(o[z]<-1e-9&&(j<0||(bland?C[z]<C[j]:o[z]<o[j]-1e-10)))j=z;
  if(j<0)break;int i=-1;double best=0;
  for(int z=0;z<m;++z){auto a=row(z);if(a[j]<=1e-9)continue;double h=a[n]/a[j];
   if(i<0||h<best-1e-9||(abs(h-best)<=1e-9&&Bv[z]<Bv[i])){best=h;i=z;}}
  if(i<0)return false;auto p=row(i);double div=p[j];p[j]=1;
  for(int h=0;h<=n;++h)p[h]/=div;
  for(int z=0;z<=m;++z)if(z!=i){auto a=row(z);double f=a[j];a[j]=0;if(abs(f)<1e-12)continue;
   for(int h=0;h<=n;++h)a[h]-=f*p[h];}swap(Bv[i],C[j]);}
 vector<double>w(n),y(m);for(int i=0;i<m;++i)if(Bv[i]<n)w[Bv[i]]=row(i)[n];
 for(int j=0;j<n;++j)if(C[j]>=n)y[C[j]-n]=o[j];
 if(!scale(w,c.w)||!scale(y,c.y))return false;
 L M=0,T=0;array<L,24> cover{};for(int i=0;i<m;++i){L val=0;T+=c.y[i];
  for(U a=ss[i];a;a&=a-1){int v=bit(a);val+=c.w[v];cover[v]+=c.y[i];}M=max(M,val);}
 L H=*min_element(cover.begin(),cover.begin()+n);if(!M||!H)return false;
 c.M=M;c.q=frac(T,H);return c.q==frac(accumulate(c.w.begin(),c.w.end(),0LL),M);
}
L mwis(U s,const A& a,const vector<L>& w){if(!s)return 0;int v=bit(s);s&=s-1;
 return max(mwis(s,a,w),w[v]+mwis(s&~a[v],a,w));}
void edges(const A& a){for(int u=0;u<n;++u)for(int v=u+1;v<n;++v)
 if(a[u]&(1u<<v))printf(" %d-%d",u,v);puts("");fflush(stdout);}
struct Cy{
 const A& a;int g,lim=160;U palette;
 U nb(U s){return ((s<<1)&palette)|(s>>(g-1))|(s>>1)|((s&1)<<(g-1));}
 bool go(A& d,U q){if(--lim<0)return false;
  while(q){int v=bit(q);q&=q-1;U ok=nb(d[v]);for(U t=a[v];t;t&=t-1){
   int u=bit(t);U h=d[u]&ok;if(!h)return false;if(h!=d[u]){d[u]=h;q|=1u<<u;}}}
  int j=-1,b=100;for(int v=0;v<n;++v){int h=pc(d[v]);if(h>1&&h<b){b=h;j=v;}}
  if(j<0)return true;for(U t=d[j];t&&lim>=0;t&=t-1){A z=d;z[j]=t&-t;
   if(go(z,1u<<j)){d=z;return true;}}return false;}
 bool cert(const V& cyc){A d;d.fill(palette);U q=0;
  for(int i=0;i<g;++i){int u=cyc[i];if((q&(1u<<u))||!(a[u]&(1u<<cyc[(i+1)%g])))
    throw runtime_error("cycle edges");q|=1u<<u;d[u]=1u<<i;}
  if(!go(d,q))return false;A fiber{};V count{};
  for(int v=0;v<n;++v){if(pc(d[v])!=1)throw runtime_error("cycle domain");fiber[bit(d[v])]|=1u<<v;}
  for(int i=0;i<g;++i){U s=0;for(int h=0;h<g/2;++h)s|=fiber[(i+2*h)%g];
   for(U t=s;t;t&=t-1){int v=bit(t);if(s&a[v])throw runtime_error("lifted set");++count[v];}}
  for(int v=0;v<n;++v)if(count[v]!=g/2)throw runtime_error("lifted marginal");return true;}
};
Q easy(const A& a){
 V dep,par,queue,cyc;dep.fill(-1);dep[0]=0;queue[0]=0;int h=0,t=1,x=-1,y=-1;
 while(h<t){int v=queue[h++];for(U z=a[v];z;z&=z-1){int u=bit(z);
  if(dep[u]<0){dep[u]=dep[v]+1;par[u]=v;queue[t++]=u;}else if(x<0&&dep[u]==dep[v]){x=u;y=v;}}}
 if(t!=n)throw runtime_error("disconnected");if(x<0)return {2,1};
 V rev;int l=0,r=0;while(x!=y){cyc[l++]=x;rev[r++]=y;x=par[x];y=par[y];}
 cyc[l++]=x;while(r)cyc[l++]=rev[--r];
 if(l>5)for(int v=0;v<n&&l>5;++v){U s=0;for(U z=a[v];z;z&=z-1)s|=a[bit(z)];s&=~(1u<<v);
  for(U z=s;z;z&=z-1){int u=bit(z);U b=a[u]&s;if(!b)continue;int j=bit(b);
   cyc={v,bit(a[v]&a[u]),u,j,bit(a[v]&a[j])};l=5;break;}}
 if(l<5||!(l&1))throw runtime_error("odd cycle");Cy c{a,l,160,(1u<<l)-1};
 return c.cert(cyc)?Q{l,l/2}:Q{0,1};
}
void test(const A& a){
 U full=(1u<<n)-1;A co{};
 for(int v=0;v<n;++v){if(pc(a[v])!=(v<k?3:2))throw runtime_error("degree");
  for(U t=a[v];t;t&=t-1)if(a[v]&a[bit(t)])throw runtime_error("triangle");
  co[v]=full^(a[v]|(1u<<v));}
 for(int v=k;v<n;++v){int x=bit(a[v]),y=bit(a[v]&(a[v]-1));
  if((a[x]&a[y])!=(1u<<v)){++folded;return;}}
 Q q=easy(a);
 if(q.first)++easycount;else{
  vector<U> ss;bk(co,0,full,0,ss);int alpha=0;for(U s:ss)alpha=max(alpha,pc(s));
  if(8*alpha<3*n){if(mwis(full,a,vector<L>(n,1))!=alpha)throw runtime_error("alpha mismatch");
   printf("INDEPENDENCE WITNESS n=%d alpha=%d edges",n,alpha);edges(a);throw runtime_error("witness");}
  if(8*alpha==3*n)++tight;
  Cert c;if(!lp(ss,c,false)&&!lp(ss,c,true)){printf("UNCERTIFIED edges");edges(a);throw runtime_error("LP");}
  for(int i=0;i<int(ss.size());++i)if(c.y[i])for(U t=ss[i];t;t&=t-1)
   if(ss[i]&a[bit(t)])throw runtime_error("cover independence");
  q=c.q;
  if(3*q.first>8*q.second){L W=accumulate(c.w.begin(),c.w.end(),0LL),M=mwis(full,a,c.w);
   if(M!=c.M||8*M>=3*W)throw runtime_error("separator mismatch");
   printf("WITNESS n=%d alpha=%d q=%lld/%lld M=%lld W=%lld w=",n,alpha,q.first,q.second,M,W);
   for(L z:c.w)printf("%lld,",z);printf(" edges");edges(a);throw runtime_error("witness");}}
 ++tested;++hist[q];
}
struct Expand{
 const Tri& t;Rot r;int m=0;array<F,14> group{};int ng=0;B rest=0;
 int u[36]{},v[36]{},p[36]{},q[36]{},ix[14][14]{};
 B sameface[36]{},far[36]{};vector<array<int,36>> perms;
 Expand(const Tri& t):t(t),r(t){
  if(n-k>3*k||k==4)return; // For k=4 even three-unit paths give n<=16.
  for(int i=0;i<t.m;++i)ng+=r.deg[i]==3;
  if(2*ng>n-k)return;ng=0;
  for(int a=0;a<t.m;++a){int b=r.head[a];for(int j=0;j<r.deg[a];++j,b=r.next[a][b]){
    if(a>=b)continue;u[m]=a;v[m]=b;p[m]=r.fid[a][b];q[m]=r.fid[b][a];
    ix[a][b]=ix[b][a]=m++;}}
  rest=(1ull<<m)-1;
  for(int a=0;a<t.m;++a)if(r.deg[a]==3){int b=r.head[a];for(int h=0;h<3;++h,b=r.next[a][b]){
    int i=ix[a][b];if(!(rest&(1ull<<i)))throw runtime_error("two adjacent degree-three dual vertices");
    group[ng][h]=i;rest^=1ull<<i;}++ng;}
  if(n==k){emit(0,0);return;}
  for(int i=0;i<m;++i)for(int j=0;j<m;++j)if(i!=j){
   if(u[i]!=u[j]&&u[i]!=v[j]&&v[i]!=u[j]&&v[i]!=v[j])continue;sameface[i]|=1ull<<j;
   if(p[i]!=p[j]&&p[i]!=q[j]&&q[i]!=p[j]&&q[i]!=q[j])far[i]|=1ull<<j;}
  vector<V> maps;canonical(t,r,&maps);if(maps.empty())throw runtime_error("empty automorphism list");
  V inv;for(int a=0;a<t.m;++a)inv[maps[0][a]]=a;
  for(int z=1;z<int(maps.size());++z){array<int,36> g{};
   for(int i=0;i<m;++i)g[i]=ix[inv[maps[z][u[i]]]][inv[maps[z][v[i]]]];perms.push_back(g);}
  tri(0,n-k,0,0);
 }
 bool allowed(int i,int h,B one,B two){
  return !(sameface[i]&two)&&!((h==2?sameface[i]:far[i])&one);
 }
 void tri(int j,int left,B one,B two){
  if(left<2*(ng-j)||left>3*(ng-j)+__builtin_popcountll(rest))return;
  if(j==ng){others(rest,left,one,two);return;}
  auto a=group[j];
  // Every primal triangle is facial in a simple 3-connected cubic plane graph.
  // One subdivision gives a four-cycle with a foldable degree-two vertex.
  // Two on the same edge require its alternate two-edge path to remain intact,
  // since otherwise replacing the three-edge path by its unsubdivided edge
  // gives a smaller triangle-free graph to which the original maps.
  for(int h:a)if(allowed(h,2,one,two))tri(j+1,left-2,one,two|(1ull<<h));
  for(int mask:{3,5,6,7}){B z=one;bool ok=true;
   for(int l=0;l<3;++l)if(mask&(1<<l)){int i=a[l];if(!allowed(i,1,z,two)){ok=false;break;}
    z|=1ull<<i;}if(ok)tri(j+1,left-pc(mask),z,two);}
 }
 void others(B avail,int left,B one,B two){
  if(!left){emit(one,two);return;}if(left<0)return;
  while(__builtin_popcountll(avail)>=left){int i=__builtin_ctzll(avail);avail&=avail-1;
   if(allowed(i,1,one,two))others(avail&~far[i],left-1,one|(1ull<<i),two);}
 }
 void emit(B one,B two){
  for(const auto& g:perms){B a=0,b=0;for(B s=one;s;s&=s-1)a|=1ull<<g[__builtin_ctzll(s)];
   if(a<one)return;if(a>one)continue;for(B s=two;s;s&=s-1)b|=1ull<<g[__builtin_ctzll(s)];
   if(b<two)return;}
  A adj{};int next=k;auto add=[&](int a,int b){if(a==b||(adj[a]&(1u<<b)))
    throw runtime_error("not simple");adj[a]|=1u<<b;adj[b]|=1u<<a;};
  for(int i=0;i<m;++i){int a=p[i],h=((one>>i)&1)+2*((two>>i)&1);
   for(int s=0;s<h;++s){add(a,next);a=next++;}add(a,q[i]);}
  if(next!=n)throw runtime_error("wrong order");test(adj);
 }
};
void status(const char* type){
 printf("%s n=%d k=%d next_kernel=%d tested=%lld tight_included=%lld folded=%lld cycle=%lld sec=%.1f hist=",
 type,n,k,ki,tested,tight,folded,easycount,sec());
 for(auto [q,z]:hist)printf("%lld/%lld:%lld ",q.first,q.second,z);puts("");fflush(stdout);
}
extern "C" int run(int seconds,int first,int last){
 start=Clock::now();deadline=start+chrono::seconds(seconds);
 try{
  for(n=first;n<=last;++n){
   tested=tight=folded=easycount=0;hist.clear();
   for(k=6;k<=n;k+=2){ki=0;int m=2+k/2;make_layer(m);
    for(const Tri& t:layers[m]){if(!(ki%16))ck();Expand ex(t);++ki;}
    if(k>=16)status("FINISHED-K");}
   status("EXHAUSTED-MINIMAL-CANDIDATES");
  }
 }catch(const exception& e){printf("STOP %s\n",e.what());status("PARTIAL");return 1;}
 return 0;
}
'''
with tempfile.TemporaryDirectory(prefix="htdual_") as tmp:
    path = Path(tmp)
    (path/"dual.cpp").write_text(src)
    subprocess.run([shutil.which("g++") or "clang++", "-O3", "-std=c++17",
                    "-shared", "-fPIC", str(path/"dual.cpp"), "-o", str(path/"dual.so")],
                   check=True)
    lib = ctypes.CDLL(os.fspath(path/"dual.so"))
    lib.run.argtypes = [ctypes.c_int]*3
    lib.run(max(1, int(282-(time.monotonic()-start))), 21, 24)
```
