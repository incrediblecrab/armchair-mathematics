```python
import base64, ctypes, json, os, shutil, subprocess, tempfile, time, zlib
from pathlib import Path
import networkx as nx

src = r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cmath>
#include <cstdio>
#include <map>
#include <numeric>
#include <set>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;
using K=string;using E=pair<int,int>;using Ed=vector<E>;using U=unsigned;
using V=array<int,24>;using A=array<U,24>;using L=long long;using Q=pair<L,L>;
using Clock=chrono::steady_clock;
Clock::time_point deadline,start;
int n,k,caporder,mode,ki;L tested,tight,fast;map<Q,L> hist;
int(*embedding)(int,const unsigned char*,unsigned long long*);
int bit(U a){return __builtin_ctz(a);}int pc(U a){return __builtin_popcount(a);}
void ck(){if(Clock::now()>deadline)throw runtime_error("budget");}
double elapsed(){return chrono::duration<double>(Clock::now()-start).count();}
K pack(Ed e){for(auto& [a,b]:e)if(a>b)swap(a,b);sort(e.begin(),e.end());K s;
    for(auto [a,b]:e){s+=char(a);s+=char(b);}return s;}
Ed unpack(const K& s){Ed e;for(int i=0;i<int(s.size());i+=2)e.emplace_back(s[i],s[i+1]);return e;}
struct Canon{
 int m;const Ed& e;array<array<int,3>,24> nb{};K best;vector<V>* maps;
 Canon(int m,const Ed& e,vector<V>* p=nullptr):m(m),e(e),maps(p){V d{};
    for(auto [a,b]:e){nb[a][d[a]++]=b;nb[b][d[b]++]=a;}visit(V{},1);}
 void visit(V c,int t){V o{},sz{};iota(o.begin(),o.begin()+m,0);
    for(;;){V key{};for(int i=0;i<m;++i){auto u=nb[i];int a=c[u[0]],b=c[u[1]],z=c[u[2]];
        if(a>b)swap(a,b);if(b>z)swap(b,z);if(a>b)swap(a,b);key[i]=((32*c[i]+a)*32+b)*32+z;}
      sort(o.begin(),o.begin()+m,[&](int a,int b){return key[a]<key[b];});
      int p=-1,j=-1;sz.fill(0);for(int h=0;h<m;++h){int v=o[h];if(key[v]!=p){++j;p=key[v];}
        c[v]=j;++sz[j];}if(++j==t)break;t=j;}
    if(t==m){Ed rel;for(auto [a,b]:e)rel.emplace_back(c[a],c[b]);K s=pack(rel);
      if(best.empty()||s<best){best=s;if(maps)maps->clear();}if(maps&&s==best)maps->push_back(c);return;}
    int j=-1;for(int h=0;h<t;++h)if(sz[h]>1&&(j<0||sz[h]<sz[j]))j=h;
    for(int v=0;v<m;++v)if(c[v]==j){V b=c;for(int h=0;h<m;++h)
      if(c[h]>j||(c[h]==j&&h!=v))++b[h];visit(b,t+1);}
 }
};
set<K> layers[25];bool made[25]{};
void layer(int m){if(made[m])return;
 if(m==2){layers[2].insert(pack({{0,1},{0,1},{0,1}}));made[2]=true;return;}
 layer(m-2);auto& good=layers[m];set<K> bad;
 int x=m-2,y=m-1,cap=max(1,(caporder-m)/2);
 for(const K& par:layers[m-2]){ck();Ed e=unpack(par);int h=e.size(),d=0;A adj{};
  for(int i=0;i<h;++i){auto [a,b]=e[i];adj[a]|=1u<<b;adj[b]|=1u<<a;d+=(i&&e[i]==e[i-1]);}
  for(int i=0;i<h;++i){if(i&&e[i]==e[i-1])continue;
   if(d+1-int(i+1<h&&e[i]==e[i+1])>cap&&m!=4)continue;Ed f=e;auto [a,b]=e[i];
   f[i]={a,x};f.insert(f.end(),{{x,y},{x,y},{y,b}});good.insert(Canon(m,f).best);}
  if(d<=1||m==4)for(int v=0;v<x;++v){Ed f;int a[3],deg=0;
   for(auto [u,z]:e){if(u==v)a[deg++]=z;else if(z==v)a[deg++]=u;else f.emplace_back(u,z);}
   if(adjacent_find(f.begin(),f.end())!=f.end())continue;
   f.insert(f.end(),{{v,a[0]},{x,a[1]},{y,a[2]},{v,x},{x,y},{y,v}});good.insert(Canon(m,f).best);}
  if(d)continue;
  vector<unsigned long long> tr;
  for(int i=0;i<h;++i){auto [a,b]=e[i];for(U t=adj[a]&adj[b];t;t&=t-1){int z=bit(t);if(z<=b)continue;
    int j=lower_bound(e.begin(),e.end(),E{a,z})-e.begin(),l=lower_bound(e.begin(),e.end(),E{b,z})-e.begin();
    tr.push_back((1ull<<i)|(1ull<<j)|(1ull<<l));}}
  if(tr.size()>4)continue;
  for(int i=0;i<h;++i)for(int j=i+1;j<h;++j){auto [a,b]=e[i];auto [u,v]=e[j];
   if(a==u||a==v||b==u||b==v)continue;auto hit=(1ull<<i)|(1ull<<j);
   if(any_of(tr.begin(),tr.end(),[&](auto t){return !(t&hit);}))continue;
   Ed f=e;f[i]={a,x};f[j]={u,y};f.insert(f.end(),{{b,x},{v,y},{x,y}});K key=Canon(m,f).best;
   if(!good.count(key)&&!bad.count(key)){int ok=embedding(m,(const unsigned char*)key.data(),nullptr);
    if(ok<0)throw runtime_error("planarity callback");(ok?good:bad).insert(key);}}
 }
 made[m]=true;printf("KERNELS k=%d retained=%zu seconds=%.1f\n",m,good.size(),elapsed());fflush(stdout);
}
Q frac(L a,L b){L g=gcd(a,b);return {a/g,b/g};}
struct Cycle{
 int g,budget=128;U all;const A& adj;
 U nb(U s){return ((s<<1)&all)|(s>>(g-1))|(s>>1)|((s&1)<<(g-1));}
 bool lift(A& d,U q){if(--budget<0)return false;while(q){int v=bit(q);q&=q-1;U ok=nb(d[v]);
  for(U t=adj[v];t;t&=t-1){int u=bit(t);U a=d[u]&ok;if(!a)return false;
   if(a!=d[u]){d[u]=a;q|=1u<<u;}}}
  int j=-1,b=100;for(int i=0;i<n;++i){int c=pc(d[i]);if(c>1&&c<b){b=c;j=i;}}
  if(j<0)return true;for(U t=d[j];t&&budget>=0;t&=t-1){A z=d;z[j]=t&-t;
   if(lift(z,1u<<j)){d=z;return true;}}return false;}
 bool cert(const V& cyc){A d;d.fill(all);U fix=0;
  for(int i=0;i<g;++i){int u=cyc[i];if((fix&(1u<<u))||!(adj[u]&(1u<<cyc[(i+1)%g])))
    throw runtime_error("odd cycle");fix|=1u<<u;d[u]=1u<<i;}
  if(!lift(d,fix))return false;
  A fiber{};V count{};for(int v=0;v<n;++v){if(pc(d[v])!=1)throw runtime_error("image");
    fiber[bit(d[v])]|=1u<<v;}
  for(int i=0;i<g;++i){U s=0;for(int j=0;j<g/2;++j)s|=fiber[(i+2*j)%g];
    for(U t=s;t;t&=t-1){int v=bit(t);if(s&adj[v])throw runtime_error("cover");++count[v];}}
  for(int v=0;v<n;++v)if(count[v]!=g/2)throw runtime_error("marginal");return true;}
};
Q easy(const A& adj){V cyc,dep,par,q;dep.fill(-1);int h=0,t=1,x=-1,y=-1;q[0]=0;dep[0]=0;
 while(h<t){int v=q[h++];for(U a=adj[v];a;a&=a-1){int u=bit(a);
  if(dep[u]<0){dep[u]=dep[v]+1;par[u]=v;q[t++]=u;}else if(x<0&&dep[u]==dep[v]){x=u;y=v;}}}
 if(t!=n)throw runtime_error("not connected");if(x<0)return {2,1};
 V rev;int l=0,r=0;while(x!=y){cyc[l++]=x;rev[r++]=y;x=par[x];y=par[y];}
 cyc[l++]=x;while(r)cyc[l++]=rev[--r];
 if(l>5)for(int v=0;v<n&&l>5;++v){U s=0;for(U a=adj[v];a;a&=a-1)s|=adj[bit(a)];s&=~(1u<<v);
  for(U a=s;a;a&=a-1){int i=bit(a);U b=adj[i]&s;if(!b)continue;
   int j=bit(b);cyc={v,bit(adj[i]&adj[v]),i,j,bit(adj[j]&adj[v])};l=5;break;}}
 if(l<5||!(l&1))throw runtime_error("cycle length");
 Cycle c{l,128,(1u<<l)-1,adj};return c.cert(cyc)?Q{l,l/2}:Q{0,1};
}
void bk(const A& co,U s,U p,U x,vector<U>& out){if(!(p|x)){out.push_back(s);return;}
 U c=p&~co[bit(p|x)];while(c){U b=c&-c;c^=b;U a=co[bit(b)];bk(co,s|b,p&a,x&a,out);p^=b;x|=b;}}
bool scale(const vector<double>& a,vector<L>& z){for(int d=1;d<=10000;++d){z.clear();bool ok=true;
 for(double x:a){L h=llround(x*d);if(h<0||abs(x*d-h)>1e-6){ok=false;break;}z.push_back(h);}
 if(ok)return true;}return false;}
struct Cert{Q q;vector<L>w,y;L M;};
bool lp(const vector<U>& ss,Cert& c,bool bland){int m=ss.size(),s=n+1;vector<double> tab((m+1)*s);
 auto row=[&](int i){return tab.data()+s*i;};vector<int>B(m),C(n);iota(C.begin(),C.end(),0);
 for(int i=0;i<m;++i){B[i]=i+n;row(i)[n]=1;for(U a=ss[i];a;a&=a-1)row(i)[bit(a)]=1;}
 double* o=row(m);fill(o,o+n,-1);
 for(int it=0;;++it){if(it>(bland?12000:160))return false;int j=-1;
  for(int z=0;z<n;++z)if(o[z]<-1e-9&&(j<0||(bland?C[z]<C[j]:o[z]<o[j]-1e-10)))j=z;
  if(j<0)break;int i=-1;double best=0;
  for(int z=0;z<m;++z){auto a=row(z);if(a[j]<=1e-9)continue;double t=a[n]/a[j];
   if(i<0||t<best-1e-9||(abs(t-best)<=1e-9&&B[z]<B[i])){best=t;i=z;}}
  if(i<0)return false;auto p=row(i);double div=p[j];p[j]=1;for(int h=0;h<=n;++h)p[h]/=div;
  for(int z=0;z<=m;++z)if(z!=i){auto a=row(z);double f=a[j];a[j]=0;if(abs(f)<1e-12)continue;
   for(int h=0;h<=n;++h)a[h]-=f*p[h];}swap(B[i],C[j]);}
 vector<double>w(n),y(m);for(int i=0;i<m;++i)if(B[i]<n)w[B[i]]=row(i)[n];
 for(int j=0;j<n;++j)if(C[j]>=n)y[C[j]-n]=o[j];
 if(!scale(w,c.w)||!scale(y,c.y))return false;L M=0,T=0;array<L,24> cover{};
 for(int i=0;i<m;++i){L val=0;T+=c.y[i];for(U a=ss[i];a;a&=a-1){int v=bit(a);
   val+=c.w[v];cover[v]+=c.y[i];}M=max(M,val);}
 L H=*min_element(cover.begin(),cover.begin()+n);if(!H||!M)return false;c.M=M;c.q=frac(T,H);
 return c.q==frac(accumulate(c.w.begin(),c.w.end(),0LL),M);
}
L mwis(U s,const A& a,const vector<L>& w){if(!s)return 0;int v=bit(s);s&=s-1;
 return max(mwis(s,a,w),w[v]+mwis(s&~a[v],a,w));}
void edges(const Ed& e){for(auto [u,v]:e)printf(" %d-%d",u,v);puts("");fflush(stdout);}
void test(const Ed& e){if(!(tested%256))ck();U full=(1u<<n)-1;A a{},co{};
 for(auto [u,v]:e){if(u==v||(a[u]&(1u<<v)))throw runtime_error("non-simple");a[u]|=1u<<v;a[v]|=1u<<u;}
 for(auto [u,v]:e)if(a[u]&a[v])throw runtime_error("triangle");
 for(int v=0;v<n;++v){if(pc(a[v])>3)throw runtime_error("degree");co[v]=full^(a[v]|(1u<<v));}
 if(mode)for(int v=k;v<n;++v){int x=bit(a[v]),y=bit(a[v]&(a[v]-1));
  if((a[x]&a[y])!=(1u<<v))return; // Fold the degree-two vertex onto another common neighbor.
 }
 Q q=easy(a);if(q.first)++fast;else{
  vector<U> ss;bk(co,0,full,0,ss);int alpha=0;for(U s:ss)alpha=max(alpha,pc(s));
  if(8*alpha<3*n){if(mwis(full,a,vector<L>(n,1))!=alpha)throw runtime_error("alpha mismatch");
   printf("INDEPENDENCE WITNESS n=%d alpha=%d E=",n,alpha);edges(e);throw runtime_error("witness");}
  if(8*alpha==3*n){++tight;if(!mode)return;} // Recheck even tight survivors in reduced mode.
  Cert c;if(!lp(ss,c,false)&&!lp(ss,c,true)){printf("UNCERTIFIED E=");edges(e);throw runtime_error("LP");}
  for(int i=0;i<int(ss.size());++i)if(c.y[i])for(U t=ss[i];t;t&=t-1)
   if(a[bit(t)]&ss[i])throw runtime_error("non-independent");
  q=c.q;if(3*q.first>8*q.second){L M=mwis(full,a,c.w),W=accumulate(c.w.begin(),c.w.end(),0LL);
   if(M!=c.M||8*M>=3*W)throw runtime_error("separator mismatch");printf("WITNESS n=%d M=%lld W=%lld w=",n,M,W);
   for(L z:c.w)printf("%lld,",z);printf(" E=");edges(e);throw runtime_error("witness");}}
 ++tested;++hist[q];
}
struct Exp{
 int m;Ed b;vector<int>d,s,lo,hi;vector<vector<int>> opts,perms,closing;vector<array<int,3>> tr;
 int val[27][3],wt[27];unsigned long long conflict[36][3][3]{},face[36]{};bool needface=false;
 const K& key;
 Exp(const K& key):key(key){Ed e=unpack(key);for(auto p:e){if(b.empty()||b.back()!=p){b.push_back(p);d.push_back(0);}++d.back();}
  m=b.size();if(k!=2&&n-k<2*(int(e.size())-m))return;
  // A digon in a loopless biconnected kernel has just two exterior edges.
  // Pairs of expanded lengths summing to four fold; otherwise both lengths
  // are 2 or 3. The 5/2-palette terminal extension is checked in Python below.
  if(mode&&k>2&&m!=int(e.size()))return;
  int ix[24][24];for(auto& row:ix)fill(row,row+24,-1);
  for(int i=0;i<m;++i){auto [a,b2]=b[i];ix[a][b2]=ix[b2][a]=i;}closing.resize(m);
  for(int i=0;i<m;++i){auto [a,b2]=b[i];for(int c=b2+1;c<k;++c){int j=ix[a][c],l=ix[b2][c];
   if(j<0||l<0)continue;closing[max({i,j,l})].push_back(tr.size());tr.push_back({i,j,l});}}
  if(n==k){if(m==int(e.size())&&tr.empty())test(e);return;}if(int(tr.size())>3*(n-k))return;
  opts.resize(m);s.resize(m);lo.resize(m+1);hi.resize(m+1);
  for(int c=0;c<27;++c){val[c][0]=c/9;val[c][1]=c/3%3;val[c][2]=c%3;wt[c]=val[c][0]+val[c][1]+val[c][2];}
  for(int i=m-1;i>=0;--i){int l=99,h=-1;for(int c=0;c<27;++c){auto [u,v,z]=val[c];
   if((d[i]==1&&(v||z))||(d[i]==2&&z)||(d[i]>=2&&(u+v<2||v<u))||(d[i]==3&&z<v))continue;
   // Shortening length 3 to length 1 is a homomorphism onto a smaller planar
   // subcubic graph unless an alternate length-2 path would become a triangle.
   if(mode&&k>2&&u==2&&none_of(tr.begin(),tr.end(),[&](auto t){return t[0]==i||t[1]==i||t[2]==i;}))continue;
   opts[i].push_back(c);l=min(l,wt[c]);h=max(h,wt[c]);}lo[i]=lo[i+1]+l;hi[i]=hi[i+1]+h;}
  if(n-k<lo[0]||n-k>hi[0])return;
  vector<V> maps;Canon canon(k,e,&maps);if(canon.best!=key)throw runtime_error("canonical mismatch");
  set<vector<int>> uniq;for(auto f:maps){vector<int> p;for(auto [u,v]:b)p.push_back(ix[f[u]][f[v]]);uniq.insert(p);}
  for(auto& p:uniq){bool id=true;for(int j=0;j<m;++j)id&=p[j]==j;if(!id)perms.push_back(p);}
  needface=mode&&k>2&&n-k>=2;
  gen(0,n-k,0,0);
 }
 void initface(){if(embedding(k,(const unsigned char*)key.data(),face)!=1)throw runtime_error("not planar");
  for(int i=0;i<m;++i)for(int j=0;j<m;++j)if(i!=j&&(face[i]&(1ull<<j))){
   auto [a,b2]=b[i];auto [u,v]=b[j];bool incident=a==u||a==v||b2==u||b2==v;
   for(int h=1;h<=2;++h)for(int z=1;z<=2;++z)if(!incident||h==2||z==2)conflict[i][h][z]|=1ull<<j;}
  needface=false;
 }
 void gen(int i,int left,unsigned long long one,unsigned long long two){
  if(left<lo[i]||left>hi[i])return;
  if(i<m){for(int c:opts[i]){int rem=left-wt[c],h=val[c][0];if(rem<lo[i+1]||rem>hi[i+1])continue;
   // Delay the embedding until we find a complete eligible length assignment.
   if(mode&&k>2&&h&&((conflict[i][h][1]&one)||(conflict[i][h][2]&two)))continue;
   s[i]=c;bool ok=true;if(c<9)for(int t:closing[i]){auto [x,y,z]=tr[t];if(s[x]<9&&s[y]<9&&s[z]<9){ok=false;break;}}
   if(ok)gen(i+1,rem,one|(h==1?1ull<<i:0),two|(h==2?1ull<<i:0));}return;}
  if(mode&&k>2){for(int j=0;j<m;++j)if(s[j]==18){
    bool ok=false;for(auto t:tr)if((t[0]==j||t[1]==j||t[2]==j)&&s[t[0]]+s[t[1]]+s[t[2]]==18){ok=true;break;}
    if(!ok)return;}
   if(needface)initface();
   // Also verify pairs in the DFS prefix traversed before the lazy initialization.
   for(int j=0;j<m;++j){int h=val[s[j]][0];if(h&&((conflict[j][h][1]&one)||(conflict[j][h][2]&two)))return;}}
  for(auto& p:perms)for(int j=0;j<m;++j){if(s[p[j]]<s[j])return;if(s[p[j]]>s[j])break;}
  Ed es;es.reserve(3*n/2);int nxt=k;for(int j=0;j<m;++j){auto [a,b2]=b[j];
   for(int z=0;z<d[j];++z){int u=a;for(int h=0;h<val[s[j]][z];++h){es.emplace_back(u,nxt);u=nxt++;}
    es.emplace_back(u,b2);}}if(nxt!=n)throw runtime_error("order");test(es);
 }
};
void status(const char* type){printf("%s mode=%d n=%d k=%d next_kernel=%d tested=%lld tight=%lld fast=%lld sec=%.1f hist=",
 type,mode,n,k,ki,tested,tight,fast,elapsed());for(auto [q,z]:hist)printf("%lld/%lld:%lld ",q.first,q.second,z);puts("");fflush(stdout);}
extern "C" int batch(int seconds,int cap,int options,int count,const int* jobs,
 int(*cb)(int,const unsigned char*,unsigned long long*)){
 start=Clock::now();deadline=start+chrono::seconds(seconds);embedding=cb;caporder=cap;
 try{for(int j=0;j<count;++j){n=jobs[5*j];mode=jobs[5*j+1];int first=jobs[5*j+2],last=jobs[5*j+3],skip=jobs[5*j+4];
  for(k=first;k<=last;k+=2){tested=tight=fast=ki=0;hist.clear();layer(k);
   for(auto& key:layers[k]){ck();if(k!=first||ki>=skip){Exp exp(key);}++ki;}status("FINISHED-K");}}
 catch(const exception& e){printf("STOP %s\n",e.what());status("PARTIAL");return 1;}return 0;
}
'''
driver = r'''
import ctypes, os, shutil, subprocess, tempfile, time
from pathlib import Path
import networkx as nx
def run(src,jobs,cap,seconds=280):
    start=time.monotonic()
    P=ctypes.POINTER(ctypes.c_ubyte); F=ctypes.POINTER(ctypes.c_ulonglong)
    CB=ctypes.CFUNCTYPE(ctypes.c_int,ctypes.c_int,P,F)
    @CB
    def emb(n,p,face):
        try:
            a=bytes(p[:3*n]); es=list(zip(a[::2],a[1::2]))
            g=nx.Graph();g.add_edges_from(es)
            ok,em=nx.check_planarity(g)
            if not ok or not face:return int(ok)
            assert len(es)==g.number_of_edges()
            ix={e:i for i,e in enumerate(es)}
            seen=set()
            for u,v in em.edges():
                if (u,v) in seen:continue
                cyc=em.traverse_face(u,v,seen)
                ids=[ix[tuple(sorted((x,y)))] for x,y in zip(cyc,cyc[1:]+cyc[:1])]
                mask=0
                for i in ids:mask|=1<<i
                for i in ids:face[i]|=mask
            return 1
        except Exception as exc:
            print("Embedding error:",repr(exc),flush=True);return -1
    with tempfile.TemporaryDirectory(prefix="htlp_") as d:
        path=Path(d);(path/"s.cpp").write_text(src)
        subprocess.run([shutil.which("g++") or "clang++","-O3","-std=c++17","-shared","-fPIC",
                        str(path/"s.cpp"),"-o",str(path/"s.so")],check=True)
        lib=ctypes.CDLL(os.fspath(path/"s.so"));I=ctypes.c_int
        lib.batch.argtypes=[I,I,I,I,ctypes.POINTER(I),CB]
        flat=[x for j in jobs for x in j]
        lib.batch(max(1,int(seconds-(time.monotonic()-start))),cap,0,len(jobs),(I*len(flat))(*flat),emb)
'''
# Exact interface certificate for two internally disjoint paths of lengths 2 or 3.
# Of the eight colors, A,B must each use three and overlap in one. For arbitrary
# exterior 3-sets of measure 3, mix the coincident and the disjoint boundary
# configurations in proportions t/3 and 1-t/3, where t is their intersection.
from itertools import combinations
colors = set(range(8))
triples = list(map(frozenset, combinations(colors, 3)))
for R,S in [(triples[0],triples[0]),(frozenset({0,1,2}),frozenset({3,4,5}))]:
    A,B = next((a,b) for a in triples for b in triples if not (a&R or b&S) and len(a&b)==1)
    C = frozenset(colors-(A|B))
    X,Y = next((x,y) for x in triples for y in triples if not (A&x or x&y or y&B))
    assert len(C)==3 and not (C&A or C&B)
    print("Digon interface R,S,A,B,C,X,Y =",*[sorted(x) for x in (R,S,A,B,C,X,Y)],flush=True)

# Preserve the reproducible solver as printed data; the runner resets its filesystem.
blob=zlib.compress(json.dumps([src,driver]).encode(),9)
print("SOLVER_B85",base64.b85encode(blob).decode(),flush=True)
exec(driver)
# The completed k<=12 prefix at n=21 had 15,611,855 graphs. Recompute the ENTIRE
# k>=14 suffix, not the partial k=14 prefix. Then test edge-maximal minimal
# candidates at larger orders, keeping these counts separate from full LP census.
run(src,[(21,0,14,20,0),(22,1,2,20,0),(23,1,2,20,0),(24,1,2,20,0),
         (22,1,22,22,0),(23,1,22,22,0),(24,1,22,24,0)],21)
```
