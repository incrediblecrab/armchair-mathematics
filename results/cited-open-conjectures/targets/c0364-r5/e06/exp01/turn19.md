```python
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess

src=r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <map>
#include <numeric>
#include <set>
#include <vector>
using namespace std;
using ll=long long;using wide=__int128;
constexpr int MAXK=17;
using V=array<int,MAXK>;using L=array<ll,MAXK>;using P=array<int,8>;using B=array<P,3>;using W=array<int,3>;
int k,pos[MAXK],ep[128],rv[128];V wt;
vector<array<int,21>> H;
struct Limit{int code;};
auto start=chrono::steady_clock::now();
double sec(){return chrono::duration<double>(chrono::steady_clock::now()-start).count();}
double deadline;
void check(){if(sec()>deadline)throw Limit{1};}
template<class A,class C>ll dot(const A&a,const C&b){ll z=0;for(int j=0;j<k;j++)z+=ll(a[j])*b[j];return z;}
int sz(P p){return accumulate(p.begin(),p.end(),0);}
int pop(int i){return __builtin_popcount(i);}
struct LR{
 B b;int a[8][9]{},rem[8][9]{},tail[8][9]{};P used{};ll n=0,cap;bool print=false;
 void row(int i){
  if(i==8){n++;
   if(print){printf("  tableau in row order, entries left to right:");
    for(int t=0;t<8;t++){printf(" /");for(int j=0;j<=t;j++)for(int s=0;s<a[t][j];s++)printf("%d",j+1);}puts("");}
   return;}
  for(int j=i;j>=0;j--){int t=b[1][j]-used[j];if(j)t=min(t,used[j-1]-used[j]);
   rem[i][j]=t;tail[i][j]=t+tail[i][j+1];}
  fill(i,0,b[2][i]-b[0][i],i?b[0][i-1]:0);
 }
 void fill(int i,int j,int left,int up){
  if(j>i){if(left)return;for(int z=0;z<=i;z++)used[z]+=a[i][z];
   row(i+1);for(int z=0;z<=i;z++)used[z]-=a[i][z];return;}
  int lo=max(0,left-tail[i][j+1]),hi=min(left,rem[i][j]);
  if(i)hi=min(hi,up-b[2][i]+left);if(i==7)lo=max(lo,b[1][j]-used[j]);
  for(int z=lo;z<=hi && n<cap;z++){a[i][j]=z;fill(i,j+1,left-z,up+(i?a[i-1][j]:0));}
 }
};
ll lr(const B&b,ll cap,bool show=false){
 if(sz(b[0])+sz(b[1])!=sz(b[2]))return 0;
 for(int i=0;i<8;i++)if(b[0][i]>b[2][i] || b[1][i]>b[2][i])return 0;
 LR t;t.b=b;t.cap=cap;t.print=show;t.row(0);return t.n;
}
B parts(V v){
 B b{};for(int j=0;j<k;j++)for(int i=0;i<wt[j];i++)b[pos[j]/7][i]+=v[j];
 int s=sz(b[0])+sz(b[1])+sz(b[2]);if(s%8)abort();reverse(b[2].begin(),b[2].end());
 for(int&x:b[2])x=s/8-x;if(b[2][7]<0)abort();return b;
}
void printb(B b){for(P p:b){printf("(");for(int i=0;i<8;i++)printf("%s%d",i?",":"",p[i]);printf(")");}}
void setup(){
 P p[256]{};int r[256]{},s[256]{},rev[256]{};array<int,7> u[256];
 for(int i=0;i<256;i++){
  int z=r[i]=pop(i);for(int j=0;j<8;j++)if(i>>j&1){p[i][--z]=j-pop(i&((1<<j)-1));rev[i]|=1<<(7-j);}
  s[i]=sz(p[i]);for(int j=1;j<=7;j++)u[i][j-1]=8*pop(i&((1<<j)-1))-r[i]*j;
 }
 for(int i=1;i<255;i++)for(int j=1;j<255;j++)if(r[i]==r[j])
 for(int m=1;m<255;m++)if(r[i]==r[m] && s[i]+s[j]==s[m] && lr({p[i],p[j],p[m]},2)==1){
  array<int,21> h;copy(u[i].begin(),u[i].end(),h.begin());copy(u[j].begin(),u[j].end(),h.begin()+7);
  copy(u[rev[m]].begin(),u[rev[m]].end(),h.begin()+14);H.push_back(h);}
 if(H.size()!=8499)abort();
 for(int w=0;w<128;w++){int a=0;for(int i=0;i<=7;i++){
  if(i==7 || (w>>i&1)){int z=i+1-a;ep[w]+=z*(z-1)/2;a=i+1;}
  if(i<7)rv[w]|=((w>>i)&1)<<(6-i);}}
}
set<W> orbit(W w){set<W> r;for(int j=0;j<2;j++){sort(w.begin(),w.end());do{r.insert(w);}while(next_permutation(w.begin(),w.end()));
 for(int&x:w)x=rv[x];}return r;}

using Face=vector<unsigned long long>;
bool sub(const Face&a,const Face&b){for(int j=0;j<(int)a.size();j++)if(a[j]&~b[j])return false;return true;}
bool has(const Face&f,int i){return f[i/64]>>(i%64)&1;}
void put(Face&f,int i){f[i/64]|=1ULL<<(i%64);}
Face meet(Face a,const Face&b){for(int j=0;j<(int)a.size();j++)a[j]&=b[j];return a;}
int card(const Face&f){int z=0;for(auto u:f)z+=__builtin_popcountll(u);return z;}
struct Cone{
 vector<V> ray,norm,hs,facet;vector<Face> zero,facerays;
 void reset(){ray.clear();norm.clear();zero.clear();for(int i=0;i<k;i++){
  V e{};e[i]=1;ray.push_back(e);norm.push_back(e);zero.push_back(Face{((1ULL<<k)-1)^(1ULL<<i)});}}
 int cut(V h){
  int n=ray.size();vector<ll>s(n);for(int i=0;i<n;i++)s[i]=dot(ray[i],h);
  auto [lo,hi]=minmax_element(s.begin(),s.end());if(*hi<=0)return -1;if(*lo>=0)return 0;
  check();int f=norm.size();if(f>=4096)throw Limit{2};
  if(f%64==0)for(auto&t:zero)t.push_back(0);
  vector<V> nr;vector<Face> nz;for(int i=0;i<n;i++)if(s[i]>=0){
   nr.push_back(ray[i]);nz.push_back(zero[i]);if(!s[i])put(nz.back(),f);}
  for(int i=0;i<n;i++)if(s[i]>0){if(!(i%16))check();for(int j=0;j<n;j++)if(s[j]<0){
   Face t=meet(zero[i],zero[j]);if(card(t)<k-2)continue;
   bool adj=true;for(int z=0;z<n;z++)if(z!=i && z!=j && sub(t,zero[z])){adj=false;break;}if(!adj)continue;
   ll g=0;L v{};for(int z=0;z<k;z++){v[z]=s[i]*ray[j][z]-s[j]*ray[i][z];g=gcd(g,v[z]);}
   V r{};for(int z=0;z<k;z++){if(v[z]/g>1000000)throw Limit{3};r[z]=v[z]/g;}
   nr.push_back(r);put(t,f);nz.push_back(move(t));if(nr.size()>4096)throw Limit{4};
  }}
  norm.push_back(h);ray.swap(nr);zero.swap(nz);return 1;
 }
 V sumr(){V q{};for(auto&r:ray)for(int j=0;j<k;j++){if(q[j]>2000000000-r[j])throw Limit{3};q[j]+=r[j];}return q;}
 bool build(){
  vector<pair<int,V>> rows;for(auto&h:H){
   V v{};int hi=-100,lo=100,g=0;for(int j=0;j<k;j++){int z=v[j]=h[pos[j]];hi=max(z,hi);lo=min(z,lo);g=gcd(z,g);}
   if(hi<=0)return false;if(lo>=0)continue;int n=0;for(int&x:v){x/=g;n+=abs(x);}rows.push_back({n,v});}
  sort(rows.begin(),rows.end());rows.erase(unique(rows.begin(),rows.end()),rows.end());for(auto&z:rows)hs.push_back(z.second);
  reset();V q{};for(int j=0;j<k;j++)q[j]=16;bool interior=false;
  for(int pass=0;pass<15;pass++){bool ok=true;for(auto&v:hs)if(dot(v,q)<=0){
    int g=0;for(int j=0;j<k;j++)g+=v[j]*v[j];
    int m=1+int(-dot(v,q)/g);for(int j=0;j<k;j++)q[j]=max(1,q[j]+m*v[j]);ok=false;}
   if(ok){interior=true;break;}}
  vector<ll> hq(hs.size());map<V,int> sep;
  for(;;){
   if(!interior){
    q=sumr();int f=-1;ll num=0,den=1;
    for(int j=0;j<(int)hs.size();j++){ll a=dot(hs[j],q);if(a>0)continue;int b=0;for(int x:hs[j])b+=abs(x);
     if(f<0 || wide(a)*den<wide(num)*b){f=j;num=a;den=b;}}
    if(f>=0){int z=cut(hs[f]);if(z<0)return false;if(!z)abort();continue;}interior=true;
   }
   if(sep.empty())for(int i=0;i<(int)hs.size();i++){hq[i]=dot(hs[i],q);if(hq[i]<=0)abort();}
   int f=-1;for(auto&r:ray){
    auto it=sep.find(r);int best=-1;
    if(it!=sep.end())best=it->second;
    else{ll num=0,den=1;for(int i=0;i<(int)hs.size();i++){ll a=-dot(hs[i],r);if(a<=0)continue;
      if(best<0 || wide(a)*den>wide(num)*hq[i]){best=i;num=a;den=hq[i];}}
     sep[r]=best;}
    if(best>=0){f=best;break;}}
   if(f<0)break;if(cut(hs[f])!=1)abort();
  }
  vector<Face> all(norm.size(),Face((ray.size()+63)/64));for(int i=0;i<(int)ray.size();i++)for(int j=0;j<(int)norm.size();j++)
   if(has(zero[i],j))put(all[j],i);
  for(int i=0;i<(int)all.size();i++){bool keep=true;for(int j=0;j<(int)all.size();j++)if(i!=j && sub(all[i],all[j]) && (all[i]!=all[j]||j<i)){keep=false;break;}
   if(keep){facet.push_back(norm[i]);facerays.push_back(all[i]);}}
  return true;
 }
};

struct Cover{
 Cone&c;V generic{};int sel[MAXK]{},index;L forms[MAXK]{};map<V,bool> cache4;
 ll leaves=0,pruned=0,reps=0;
 Cover(Cone&q):c(q){int g=8;for(int j=0;j<k;j++)g=gcd(g,wt[j]);index=8/g;
  for(auto&r:c.ray){int m=8/gcd(8LL,dot(r,wt));for(int j=0;j<k;j++)r[j]*=m;}generic=c.sumr();}
 bool four(V x){auto it=cache4.find(x);if(it!=cache4.end())return it->second;
  return cache4[x]=lr(parts(x),4)==4;}
 void verify(V v){
  reps++;if(!four(v)){
   B b=parts(v);printf("SURVIVOR ");printb(b);printf(" exhaustive unit=%lld\n",lr(b,4,true));
   for(int M=2;M<=8;M++){B z=b;for(P&p:z)for(int&x:p)x*=M;ll a=lr(z,1LL<<60);
    printf("F(%d)=%lld\n",M,a);if(a!=2*M+1 && a!=(M+2)*(M+1)/2)break;}exit(0);}
 }
 void leaf(){
  if((leaves++&63)==0)check();ll m[MAXK][2*MAXK]{},prev=1;
  for(int i=0;i<k;i++)for(int j=0;j<k;j++){m[i][j]=c.ray[sel[j]][i];m[i][k+j]=i==j;}
  for(int j=0;j<k;j++){int p=j;while(p<k&&!m[p][j])p++;if(p==k)abort();
   if(p!=j)for(int z=j;z<2*k;z++)swap(m[j][z],m[p][z]);ll a=m[j][j];
   for(int i=0;i<k;i++)if(i!=j){ll b=m[i][j];for(int z=j+1;z<2*k;z++){
     ll u=a*m[i][z]-b*m[j][z];if(u%prev)abort();u/=prev;if(abs(u)>1000000000)throw Limit{5};m[i][z]=u;}
    m[i][j]=0;}prev=a;}
  ll d=abs(prev);if(d%index)abort();if(d>65536)throw Limit{6};
  bool op[MAXK];for(int i=0;i<k;i++){wide s=0;for(int j=0;j<k;j++){if(prev<0)m[i][k+j]=-m[i][k+j];s+=wide(m[i][k+j])*generic[j];}
   if(!s)for(int j=0;j<k&&!s;j++)s=m[i][k+j];op[i]=s>0;}
  auto emit=[&](const V&u){V v{};for(int i=0;i<k;i++){
    ll s=0;for(int j=0;j<k;j++)s+=ll(c.ray[sel[j]][i])*(u[j]?u[j]:(op[j]?d:0));
    if(s%d || s/d>100000000)abort();v[i]=s/d;}
   if(dot(v,wt)%8)return false;for(auto&h:c.facet)if(dot(h,v)<=0)abort();verify(v);return true;};
  if(d==index){if(!emit(V{}))abort();return;}
  set<V> seen;vector<V> Q(1);seen.insert(V{});
  for(size_t i=0;i<Q.size();i++)for(int j=0;j<k;j++){V z{};
   for(int a=0;a<k;a++){ll s=(Q[i][a]+m[a][k+j])%d;z[a]=s<0?s+d:s;}
   if(seen.insert(z).second)Q.push_back(z);}
  if(Q.size()!=d)abort();int kept=0;for(auto&u:Q)kept+=emit(u);if(kept!=d/index)abort();
 }
 void pull(const Face&face,int dim,bool integral,V witness){
  int depth=k-dim;
  if(card(face)==dim){int j=depth;for(int i=0;i<(int)c.ray.size();i++)if(has(face,i))sel[j++]=i;leaf();return;}
  vector<pair<Face,int>> sides;
  for(int j=0;j<(int)c.facet.size();j++){auto v=meet(face,c.facerays[j]);if(v==face||!card(v))continue;
   bool skip=false;for(auto&s:sides)if(sub(v,s.first)){skip=true;break;}if(skip)continue;
   sides.erase(remove_if(sides.begin(),sides.end(),[&](auto&s){return sub(s.first,v);}),sides.end());sides.push_back({move(v),j});}
  int a=-1,best=-1;for(int i=0;i<(int)c.ray.size();i++)if(has(face,i)){
   int s=0;for(auto&z:sides)s+=has(z.first,i);if(s>best){a=i;best=s;}}
  if(a<0||best==(int)sides.size())abort();sel[depth]=a;
  for(auto&[f,j]:sides)if(!has(f,a)){
   bool whole=integral;V g=witness;
   if(whole){
    auto&h=c.facet[j];ll height=dot(h,c.ray[a]);if(height<=0)abort();L u{};
    for(int z=0;z<k;z++){
     wide s=8LL*h[z];for(int t=0;t<depth;t++)s-=wide(dot(h,c.ray[sel[t]]))*forms[t][z];
     if(s%height || s/height>10000000 || s/height< -10000000){whole=false;break;}u[z]=s/height;}
    if(whole){whole=false;
     for(int t=0;t<8 && !whole;t++){bool ok=true;for(int z=0;z<k;z++)if((u[z]-t*wt[z])%8){ok=false;break;}whole=ok;}
    }
    if(whole){
     forms[depth]=u;wide s=0;for(int z=0;z<k;z++)s+=wide(u[z])*generic[z];
     if(!s)for(int z=0;z<k&&!s;z++)s=u[z];
     if(s>0){for(int z=0;z<k;z++)g[z]+=c.ray[a][z];if(four(g)){pruned++;continue;}}
    }
   }
   pull(f,dim-1,whole,g);
  }
 }
 void run(){Face all((c.ray.size()+63)/64);for(int i=0;i<(int)c.ray.size();i++)put(all,i);
  pull(all,k,true,V{});}
};
int main(){
 setvbuf(stdout,nullptr,_IOLBF,0);setup();
 P l={3,3,2,2,1,1,0,0};B control={l,l,P{4,4,4,4,2,2,2,2}};
 printf("strict stat-one plane control ");printb(control);puts("");
 for(int M=1;M<=5;M++){auto b=control;for(auto&p:b)for(auto&x:p)x*=M;printf(" F(%d)=%lld\n",M,lr(b,1LL<<60,M==1));}
 map<int,vector<W>> groups;map<W,int> ix12;int index12=0;
 for(int a=0;a<128;a++)for(int b=a;b<128;b++)for(int c=b;c<128;c++){
  W w={a,b,c};int num=pop(a)+pop(b)+pop(c),s=21-ep[a]-ep[b]-ep[c];
  if(num<12 || num>17 || s<3 || *orbit(w).begin()!=w)continue;
  if(num==12)ix12[w]=index12++;
  groups[s].push_back(w);
 }
 for(int s=3;s<=5;s++){
  map<int,int> size,prior;for(auto w:groups[s]){int n=pop(w[0])+pop(w[1])+pop(w[2]);size[n]++;if(n==12&&ix12[w]<7092)prior[n]++;}
  printf("stat=%d candidate orbits by positive gaps",s);for(auto [n,count]:size)printf(" %d:%d(prior %d)",n,count,prior[n]);puts("");
 }
 for(auto&[s,ws]:groups){
  if(sec()>243)break;
  // Large repeated blocks give a low flag statistic even well above 11
  // gaps. Prioritize this entire stratum over a prefix in mask order.
  map<int,ll> n,o;ll cells=0,pruned=0,reps=0;int done=0;
  for(auto w:ws){
   k=pop(w[0])+pop(w[1])+pop(w[2]);
   if(k==12 && ix12[w]<7092){n[2]++;o[2]+=orbit(w).size();done++;continue;}
   if(sec()>243)break;
   deadline=min(245.,sec()+2.);int j=0;
   for(int i=0;i<21;i++)if(w[i/7]>>(i%7)&1){pos[j]=i;wt[j++]=1+i%7;}
   int key=0;try{Cone c;if(c.build()){Cover q(c);q.run();cells+=q.leaves;pruned+=q.pruned;reps+=q.reps;key=1;}}
   catch(const Limit&e){key=10+e.code;}
   if(key>2 && !n[key])printf("first incomplete stat=%d masks=(%d,%d,%d) key=%d\n",s,w[0],w[1],w[2],key);
   n[key]++;o[key]+=orbit(w).size();done++;
  }
  printf("stat=%d processed=%d/%zu; keys 0=impossible 1=new four-hive cover 2=already exhausted in run 15; key:orbits:ordered",s,done,ws.size());
  for(auto [i,z]:n)printf(" %d:%lld:%lld",i,z,o[i]);printf("; cells=%lld subtrees pruned=%lld strict lattice representatives=%lld elapsed=%.1f\n",cells,pruned,reps,sec());
 }
}
'''
with TemporaryDirectory() as d:
    p=Path(d)/"strata.cc";p.write_text(src)
    exe=str(Path(d)/"strata")
    subprocess.run(["c++","-O3","-std=c++17",str(p),"-o",exe],check=True)
    subprocess.run([exe],check=True)
```
