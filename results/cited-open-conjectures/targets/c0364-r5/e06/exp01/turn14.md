```python
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess

src=r'''
#include <algorithm>
#include <array>
#include <bitset>
#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <map>
#include <numeric>
#include <set>
#include <vector>
using namespace std;
using ll=long long;using big=__int128;
constexpr int MAXK=11,LIM=1152;
using V=array<int,MAXK>;using W=array<int,3>;using P=array<int,8>;using B=array<P,3>;
using Face=bitset<LIM>;
int K,ep[128],rv[128],pos[MAXK];V wt{};
vector<array<int,21>> H;
struct Limit{int code;};
auto start=chrono::steady_clock::now();
double sec(){return chrono::duration<double>(chrono::steady_clock::now()-start).count();}
double deadline;
void check(){if(sec()>deadline)throw Limit{1};}
ll dot(const V&a,const V&b){ll z=0;for(int j=0;j<K;j++)z+=ll(a[j])*b[j];return z;}
int sz(P a){return accumulate(a.begin(),a.end(),0);}
int pop(int x){return __builtin_popcount(x);}
struct Tab{
 B b;P used{};int a[8][8]{},upb[8][8]{},tail[8][9]{};ll n=0,cap;
 void row(int i){
  if(i==8){n++;return;}
  for(int j=i;j>=0;j--){
   int u=b[1][j]-used[j];if(j)u=min(u,used[j-1]-used[j]);
   upb[i][j]=u;tail[i][j]=tail[i][j+1]+u;
  }
  fill(i,0,b[2][i]-b[0][i],i?b[0][i-1]:0);
 }
 void fill(int i,int j,int left,int up){
  if(j>i){
   if(left)return;
   for(int z=0;z<=i;z++)used[z]+=a[i][z];
   row(i+1);for(int z=0;z<=i;z++)used[z]-=a[i][z];return;
  }
  int hi=min(left,upb[i][j]),lo=max(0,left-tail[i][j+1]);
  if(i)hi=min(hi,up-(b[2][i]-left));
  if(i==7)lo=max(lo,b[1][j]-used[j]);
  for(int z=lo;z<=hi && n<cap;z++){
   a[i][j]=z;fill(i,j+1,left-z,up+(i?a[i-1][j]:0));
  }
 }
};
ll lr(const B&b,ll cap){
 if(sz(b[0])+sz(b[1])!=sz(b[2]))return 0;
 for(int i=0;i<8;i++)if(b[0][i]>b[2][i] || b[1][i]>b[2][i])return 0;
 Tab t;t.b=b;t.cap=cap;t.row(0);return t.n;
}
void setup(){
 P p[256]{};int s[256]{},r[256]{},rev[256]{};array<int,7> u[256];
 for(int i=0;i<256;i++){
  int z=r[i]=pop(i);
  for(int j=0;j<8;j++)if(i>>j&1){p[i][--z]=j-pop(i&((1<<j)-1));rev[i]|=1<<(7-j);}
  s[i]=sz(p[i]);for(int j=1;j<=7;j++)u[i][j-1]=8*pop(i&((1<<j)-1))-r[i]*j;
 }
 for(int i=1;i<255;i++)for(int j=1;j<255;j++)if(r[i]==r[j])
 for(int k=1;k<255;k++)if(r[i]==r[k] && s[i]+s[j]==s[k] && lr({p[i],p[j],p[k]},2)==1){
  array<int,21> h;copy(u[i].begin(),u[i].end(),h.begin());copy(u[j].begin(),u[j].end(),h.begin()+7);
  copy(u[rev[k]].begin(),u[rev[k]].end(),h.begin()+14);H.push_back(h);
 }
 if(H.size()!=8499)abort();
 for(int w=0;w<128;w++){int a=0;
  for(int j=0;j<=7;j++){
   if(j==7 || (w>>j&1)){int k=j+1-a;ep[w]+=k*(k-1)/2;a=j+1;}
   if(j<7)rv[w]|=((w>>j)&1)<<(6-j);
  }
 }
}
set<W> orbit(W w){set<W> o;for(int j=0;j<2;j++){
 sort(w.begin(),w.end());do{o.insert(w);}while(next_permutation(w.begin(),w.end()));
 for(int&x:w)x=rv[x];}return o;}
B boundary(V v){B b{};
 for(int j=0;j<K;j++)for(int i=0;i<wt[j];i++)b[pos[j]/7][i]+=v[j];
 int s=sz(b[0])+sz(b[1])+sz(b[2]);if(s%8)abort();reverse(b[2].begin(),b[2].end());
 for(int&x:b[2])x=s/8-x;if(b[2][7]<0)abort();return b;}
void printb(B b){for(P p:b){printf("(");for(int i=0;i<8;i++)printf("%s%d",i?",":"",p[i]);printf(")");}}
bool sub(const Face&a,const Face&b){return (a&b)==a;}
struct Cone{
 vector<V> ray,norm,facets,hs;vector<Face> zero,fac;
 bool prepare(){
  vector<pair<int,V>> sorted;
  for(auto &full:H){
   V h{};int hi=-1000,lo=1000,g=0;
   for(int j=0;j<K;j++){int x=h[j]=full[pos[j]];hi=max(hi,x);lo=min(lo,x);}
   if(hi<=0)return false;if(lo>=0)continue;
   for(int j=0;j<K;j++)g=gcd(g,h[j]);int s=0;for(int&x:h){x/=g;s+=abs(x);}
   sorted.push_back({s,h});
  }
  sort(sorted.begin(),sorted.end());sorted.erase(unique(sorted.begin(),sorted.end()),sorted.end());
  for(auto&p:sorted)hs.push_back(p.second);return true;
 }
 void reset(){
  ray.clear();norm.clear();zero.clear();
  for(int i=0;i<K;i++){
   V v{};v[i]=1;ray.push_back(v);norm.push_back(v);
   Face b;for(int j=0;j<K;j++)if(i!=j)b.set(j);zero.push_back(b);
  }
 }
 int cut(const V&h,int lim){
  int n=ray.size();ll s[LIM],lo=1LL<<60,hi=-lo;
  for(int i=0;i<n;i++){s[i]=dot(h,ray[i]);lo=min(lo,s[i]);hi=max(hi,s[i]);}
  if(hi<=0)return -1;if(lo>=0)return 0;
  int f=norm.size();if(f>=lim)throw Limit{2};
  vector<V> nr;vector<Face> nt;
  for(int i=0;i<n;i++)if(s[i]>=0){
   nr.push_back(ray[i]);Face t=zero[i];if(!s[i])t.set(f);nt.push_back(t);
  }
  for(int i=0;i<n;i++)if(s[i]>0)for(int j=0;j<n;j++)if(s[j]<0){
   Face t=zero[i]&zero[j];if(t.count()<K-2)continue;
   bool adjacent=true;for(int z=0;z<n;z++)if(z!=i && z!=j && sub(t,zero[z])){adjacent=false;break;}
   if(!adjacent)continue;
   ll g=0,z[MAXK];for(int k=0;k<K;k++){z[k]=s[i]*ray[j][k]-s[j]*ray[i][k];g=gcd(g,z[k]);}
   V v{};for(int k=0;k<K;k++){if(z[k]/g>1000000)throw Limit{3};v[k]=z[k]/g;}
   nr.push_back(v);t.set(f);nt.push_back(t);if(nr.size()>lim)throw Limit{4};
  }
  ray.swap(nr);zero.swap(nt);norm.push_back(h);check();return 1;
 }
 V sumr(){V q{};for(auto&r:ray)for(int i=0;i<K;i++){
   if(q[i]>2000000000-r[i])throw Limit{3};q[i]+=r[i];}return q;}
 bool build(){
  if(!prepare())return false;
  reset();
  try{for(auto &h:hs)if(cut(h,130)<0)return false;}
  catch(const Limit&e){
   if(e.code==1)throw;
   reset();bool inside=false;vector<ll> hq(hs.size());map<V,int> sep;
   for(;;){
    if(!inside){
     V q=sumr();int f=-1;ll worst=0,scale=1;
     for(int i=0;i<(int)hs.size();i++){
      ll a=hq[i]=dot(q,hs[i]);if(a>0)continue;
      int b=0;for(int x:hs[i])b+=abs(x);
      if(f<0 || big(a)*scale<big(worst)*b){f=i;worst=a;scale=b;}
     }
     if(f>=0){int k=cut(hs[f],LIM);if(k<0)return false;if(!k)abort();continue;}
     inside=true;
    }
    int f=-1;
    for(const V&r:ray){
     auto z=sep.find(r);int best=-1;
     if(z==sep.end()){
      ll num=0,den=1;
      for(int i=0;i<(int)hs.size();i++){
       ll a=-dot(r,hs[i]);if(a<=0)continue;
       if(best<0 || big(a)*den>big(num)*hq[i]){num=a;den=hq[i];best=i;}
      }sep[r]=best;
     }else best=z->second;
     if(best>=0){f=best;break;}
    }
    if(f<0)break;if(cut(hs[f],LIM)!=1)abort();
   }
  }
  vector<Face> inc(norm.size());
  for(int i=0;i<(int)ray.size();i++)for(int j=0;j<(int)norm.size();j++)if(zero[i][j])inc[j].set(i);
  for(int i=0;i<(int)inc.size();i++){
   bool take=true;
   for(int j=0;j<(int)inc.size();j++)if(i!=j && sub(inc[i],inc[j]) && (inc[i]!=inc[j] || j<i)){take=false;break;}
   if(take){facets.push_back(norm[i]);fac.push_back(inc[i]);}
  }
  return true;
 }
};
struct Cover{
 Cone&c;V generic{};int index,sel[MAXK]{};ll cells=0,volume=0,npoints=0;
 struct Point{V v;vector<ll>s;};vector<Point> minimal;
 Cover(Cone&cc):c(cc){int g=8;for(int j=0;j<K;j++)g=gcd(g,wt[j]);index=8/g;
  for(V&r:c.ray){int m=8/gcd(8LL,dot(r,wt));for(int j=0;j<K;j++)r[j]*=m;}generic=c.sumr();}
 void point(V v){npoints++;vector<ll>s;
  for(auto f:c.facets){ll a=dot(v,f);if(a<=0)abort();s.push_back(a);}
  if(*min_element(v.begin(),v.begin()+K)<=0)abort();
  auto le=[](const vector<ll>&a,const vector<ll>&b){for(int i=0;i<(int)a.size();i++)if(a[i]>b[i])return false;return true;};
  for(auto &p:minimal)if(le(p.s,s))return;
  minimal.erase(remove_if(minimal.begin(),minimal.end(),[&](const Point&p){return le(s,p.s);}),minimal.end());
  minimal.push_back({v,s});
 }
 void simplex(){
  if((cells++&63)==0)check();ll m[MAXK][2*MAXK]{},prev=1;
  for(int i=0;i<K;i++)for(int j=0;j<K;j++){m[i][j]=c.ray[sel[j]][i];m[i][K+j]=(i==j);}
  for(int j=0;j<K;j++){
   int p=j;while(p<K && !m[p][j])p++;if(p==K)abort();
   if(p!=j)for(int k=j;k<2*K;k++)swap(m[j][k],m[p][k]);
   ll a=m[j][j];
   for(int i=0;i<K;i++)if(i!=j){ll b=m[i][j];
    for(int k=j+1;k<2*K;k++){
     ll u=a*m[i][k]-b*m[j][k];if(u%prev)abort();u/=prev;
     if(abs(u)>1000000000)throw Limit{5};m[i][k]=u;
    }m[i][j]=0;
   }prev=a;
  }
  ll d=abs(prev);if(d%index)abort();volume+=d/index;
  if(volume>1000000 || d>65536)throw Limit{6};
  if(prev<0)for(auto &row:m)for(int j=K;j<2*K;j++)row[j]=-row[j];
  bool op[MAXK];for(int i=0;i<K;i++){big s=0;for(int j=0;j<K;j++)s+=big(m[i][K+j])*generic[j];
   if(!s)for(int j=0;j<K && !s;j++)s=m[i][K+j];if(!s)abort();op[i]=(s>0);}
  auto emit=[&](const V&u){V v{};
   for(int i=0;i<K;i++){ll s=0;for(int j=0;j<K;j++)s+=ll(c.ray[sel[j]][i])*(u[j]?u[j]:(op[j]?d:0));
    if(s%d || s/d>100000000)abort();v[i]=s/d;}
   if(dot(v,wt)%8)return false;point(v);return true;};
  if(d==index){if(!emit(V{}))abort();return;}
  set<V> seen;vector<V> q(1);seen.insert(V{});
  for(size_t i=0;i<q.size();i++)for(int j=0;j<K;j++){
   V u{};for(int k=0;k<K;k++){ll a=(q[i][k]+m[k][K+j])%d;u[k]=a<0?a+d:a;}
   if(seen.insert(u).second)q.push_back(u);
  }
  if(q.size()!=d)abort();ll kept=0;for(auto&u:q)kept+=emit(u);if(kept!=d/index)abort();
 }
 void pull(Face face,int dim){
  if(face.count()==dim){
   int j=K-dim;for(int i=0;i<(int)c.ray.size();i++)if(face[i])sel[j++]=i;simplex();return;
  }
  vector<Face> sides;
  for(const Face&f:c.fac){Face v=face&f;if(v==face || v.none())continue;
   bool skip=false;for(auto&s:sides)if(sub(v,s)){skip=true;break;}if(skip)continue;
   sides.erase(remove_if(sides.begin(),sides.end(),[&](const Face&s){return sub(s,v);}),sides.end());sides.push_back(v);
  }
  int a=-1,best=-1;for(int i=0;i<(int)c.ray.size();i++)if(face[i]){
   int s=0;for(auto&v:sides)s+=v[i];if(s>best){a=i;best=s;}}
  if(a<0 || best==(int)sides.size())abort();
  sel[K-dim]=a;for(auto&v:sides)if(!v[a])pull(v,dim-1);
 }
 void run(){Face all;for(int j=0;j<(int)c.ray.size();j++)all.set(j);pull(all,K);if(npoints!=volume)abort();}
};
int main(){
 setvbuf(stdout,nullptr,_IOLBF,0);setup();
 for(K=9;K<=MAXK && sec()<235;K++){
  vector<W> all;for(int a=0;a<128;a++)for(int b=a;b<128;b++)for(int c=b;c<128;c++){
   W w={a,b,c};
   if(pop(a)+pop(b)+pop(c)==K && 21-ep[a]-ep[b]-ep[c]>=3 && *orbit(w).begin()==w)all.push_back(w);
  }
  printf("K=%d candidate orbits %zu\n",K,all.size());
  map<int,ll> n,o;map<int,W> first;ll cells=0,volume=0,ng=0;int done=0;
  for(W w:all){
   if(sec()>235)break;deadline=min(237.,sec()+3.);
   int j=0;for(int i=0;i<21;i++)if(w[i/7]>>(i%7)&1){pos[j]=i;wt[j++]=1+i%7;}
   if(j!=K)abort();int key=0;
   try{
    Cone c;if(c.build()){
     Cover v(c);v.run();key=1;
     for(auto &pt:v.minimal){B b=boundary(pt.v);ll f=lr(b,4);
      if(f<4){
       printf("SURVIVOR masks=%d,%d,%d exhaustive F(1)=%lld ",w[0],w[1],w[2],f);printb(b);puts("");
       for(int M=2;M<=8;M++){B z=b;for(P&p:z)for(int&x:p)x*=M;ll a=lr(z,1LL<<60);
        printf("F(%d)=%lld\n",M,a);if(f==3 && a!=2*M+1 && a!=(M+1)*(M+2)/2)break;}
       return 0;
      }
     }
     if(!n[1]){B b=boundary(v.minimal[0].v);
      printf("first positive (%d,%d,%d): %zu minimal, one boundary ",w[0],w[1],w[2],v.minimal.size());
      printb(b);printf(" exact c=%lld\n",lr(b,1LL<<60));}
     cells+=v.cells;volume+=v.volume;ng+=v.minimal.size();
    }
   }catch(const Limit&e){key=10+e.code;}
   n[key]++;o[key]+=orbit(w).size();first.emplace(key,w);done++;
   if(done%5000==0)printf("progress %d; covered %lld; %.1fs\n",done,n[1],sec());
  }
  printf("K=%d processed %d/%zu; keys 0=infeasible 1=covered 11=time 12=facets 13=ray-coords 14=rays 15=elimination 16=volume\n",K,done,all.size());
  for(auto [k,v]:n){auto w=first[k];printf(" key=%d orbits=%lld ordered=%lld first=(%d,%d,%d)\n",k,v,o[k],w[0],w[1],w[2]);}
  printf("cells=%lld half_open_reps_with_multiplicity=%lld minimal_verified=%lld elapsed=%.1f\n",cells,volume,ng,sec());
 }
}
'''
with TemporaryDirectory() as td:
    p=Path(td)/"test.cc";p.write_text(src)
    exe=str(Path(td)/"test")
    subprocess.run(["c++","-O3","-std=c++17",str(p),"-o",exe],check=True)
    subprocess.run([exe],check=True)
```
