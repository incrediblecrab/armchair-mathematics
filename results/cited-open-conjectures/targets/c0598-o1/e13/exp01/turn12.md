```python
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess

src = r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <map>
#include <numeric>
#include <set>
#include <tuple>
#include <vector>
using namespace std;
using I=vector<int>;
using H=I;
using U=uint64_t;
using V=vector<U>;
using Mat=vector<V>;
using C=array<int,3>;
using R=vector<pair<C,int>>;
using Clock=chrono::steady_clock;
int wt(int x){return __builtin_popcount((unsigned)x);}
int pop(U x){return __builtin_popcountll(x);}
int ct(U x){return __builtin_ctzll(x);}
int sizebits(const V&z){int k=0;for(U x:z)k+=pop(x);return k;}
void put(V&z,int v){z[v/64]|=U(1)<<(v%64);}
void del(V&z,int v){z[v/64]&=~(U(1)<<(v%64));}
bool has(const V&z,int v){return (z[v/64]>>(v%64))&1;}
I list(const V&z){I v;for(int j=0;j<(int)z.size();j++)for(U s=z[j];s;s&=s-1)v.push_back(64*j+ct(s));return v;}
I adj(const H&h){I a=h;for(int i=0;i<(int)h.size();i++)for(int s=h[i];s;s&=s-1)a[ct(s)]|=1<<i;return a;}
int diag(const H&h){return (h[2]&1)+(h[3]&2);}
C om(int i){C c;int j=0;for(int v=0;v<4;v++)if(v!=i)c[j++]=v;return c;}
R initial(const H&h){R r;for(int v=4;v<(int)h.size();v++)r.push_back({om(ct(h[v]&15)),v});return r;}
int cat[16],all=2047;
vector<pair<int,int>> F4[64];
I F5[1024];
void tables(){
 int j=0;for(int s=1;s<16;s++)if(wt(s)>1)cat[s]=1<<(j++);
 I p={0,1,2,3,4,5};
 do{
  int pos[6];for(int i=0;i<6;i++)pos[p[i]]=i;
  auto edge=[&](int a,int b){return abs(pos[a]-pos[b])==1;};
  for(int k:{4,5}){
   int g=0,b=0,x=0,y=0;
   for(int i=0;i<k;i++){for(int j=i+1;j<k;j++,b++)if(edge(i,j))g|=1<<b;
    if(edge(i,k))x|=1<<i;if(k==4&&edge(i,5))y|=1<<i;}
   if(k==5)F5[g].push_back(x);
   else if(edge(4,5))F4[g].push_back({x,y});
  }
 }while(next_permutation(p.begin(),p.end()));
 for(auto &v:F4){sort(v.begin(),v.end());v.erase(unique(v.begin(),v.end()),v.end());}
 for(auto &v:F5){sort(v.begin(),v.end());v.erase(unique(v.begin(),v.end()),v.end());}
}
int sig(const I&a,const I&vs){int g=0,b=0;for(int i=0;i<(int)vs.size();i++)for(int j=i+1;j<(int)vs.size();j++,b++)if(a[vs[i]]>>vs[j]&1)g|=1<<b;return g;}
long long pcount(const I&a,int v,int ban,int depth){if(depth==6)return 1;long long t=0;for(int z=a[v]&~ban;z;z&=z-1){int u=ct(z);t+=pcount(a,u,ban|a[v]|(1<<u),depth+1);}return t;}
struct Arena{
 H h;I a,T;int n,Vn,w;
 Mat N,safe;vector<C> cops;map<C,int> ix;vector<I> M;
 Arena(const H&hh,int P,const I* from=nullptr):h(hh),a(adj(h)),n(h.size()){
  vector<pair<int,int>> forbid;
  for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)for(int k=j+1;k<n;k++)for(int l=k+1;l<n;l++)for(int u=l+1;u<n;u++){
   I s={i,j,k,l,u};int m=(1<<i)|(1<<j)|(1<<k)|(1<<l)|(1<<u);
   for(int p:F5[sig(a,s)]){int z=0;for(int b=0;b<5;b++)if(p>>b&1)z|=1<<s[b];forbid.push_back({m,z});}
  }
  auto add=[&](int t){
   int s=t&15;if(!s||(cat[s]&&!(cat[s]&P)))return;
   for(auto [m,v]:forbid)if((t&m)==v)return;
   T.push_back(t);
  };
  if(from){for(int t:*from){add(t);add(t|(1<<(n-1)));}}
  else for(int t=1;t<(1<<n);t++)add(t);
  Vn=n+T.size();w=(Vn+63)/64;N.assign(Vn,V(w));
  for(int i=0;i<n;i++)for(int j=0;j<n;j++)if(i==j||(a[i]>>j&1))put(N[i],j);
  for(int i=0;i<(int)T.size();i++){
   int v=n+i;for(int s=T[i];s;s&=s-1){put(N[v],ct(s));put(N[ct(s)],v);}
   for(int u=n;u<Vn;u++)put(N[v],u);
  }
  for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)for(int k=j+1;k<n;k++)for(int l=k+1;l<n;l++){
   I s={i,j,k,l};auto &f=F4[sig(a,s)];if(f.empty())continue;
   array<I,16>L;array<V,16>Q;for(auto &z:Q)z.assign(w,0);
   for(int b=0;b<(int)T.size();b++){int t=T[b];int m=((t>>i)&1)|(((t>>j)&1)<<1)|(((t>>k)&1)<<2)|(((t>>l)&1)<<3);
    L[m].push_back(n+b);put(Q[m],n+b);}
   for(auto [x,y]:f)if(!L[y].empty())for(int v:L[x])for(int b=0;b<w;b++)N[v][b]&=~Q[y][b];
  }
  for(int i=0;i<Vn;i++)if(!has(N[i],i))abort();
  for(int i=0;i<n;i++)for(int j=i;j<n;j++)for(int k=j;k<n;k++){C c={i,j,k};ix[c]=cops.size();cops.push_back(c);}
  int nc=cops.size();I seen(nc,-1);
  for(int c=0;c<nc;c++){
   auto [i,j,k]=cops[c];I m;
   for(int p=a[i]|(1<<i);p;p&=p-1)for(int q=a[j]|(1<<j);q;q&=q-1)for(int s=a[k]|(1<<k);s;s&=s-1){
    C d={ct(p),ct(q),ct(s)};sort(d.begin(),d.end());int h=ix.at(d);if(seen[h]!=c){seen[h]=c;m.push_back(h);}
   }
   sort(m.begin(),m.end());M.push_back(move(m));
   V z(w,~U(0));if(Vn%64)z.back()=(U(1)<<(Vn%64))-1;
   for(int b=0;b<w;b++)z[b]&=~(N[i][b]|N[j][b]|N[k][b]);safe.push_back(move(z));
  }
 }
 vector<Mat> game(int P,const R&r,bool norain,bool concrete=false,bool ranks=false){
  Mat z=safe;int nc=z.size();I idx;for(auto [c,v]:r)idx.push_back(ix.at(c));
  V allow(w);for(int i=0;i<n;i++)put(allow,i);
  if(!concrete)for(int i=0;i<(int)T.size();i++)if(!cat[T[i]&15]||(cat[T[i]&15]&P))put(allow,n+i);
  for(auto &v:z)for(int b=0;b<w;b++)v[b]&=allow[b];
  if(norain&&!concrete){
   array<I,4>L;for(auto [c,v]:r)for(int i=0;i<4;i++)if(c==om(i))L[i].push_back(v);
   for(int o=0;o<4;o++){C c=om(o);V&f=z[ix.at(c)];
    for(int i:L[c[0]])for(int j:L[c[1]])if(a[i]>>j&1)for(int k:L[c[2]])if((a[i]>>k&1)&&(a[j]>>k&1))
     for(int b=0;b<w;b++)f[b]&=~(N[i][b]&N[j][b]&N[k][b]);
   }
  }
  vector<Mat> hist;
  for(;;){
   if(!concrete){
    for(int i=0;i<(int)r.size();i++)if(!has(z[idx[i]],r[i].second))return {};
    for(auto &v:z)if(!sizebits(v))return {};
   }
   if(ranks)hist.push_back(z);
   Mat u(nc,V(w));for(int c=0;c<nc;c++)for(int b=0;b<w;b++)for(U s=z[c][b];s;s&=s-1){
    const V &f=N[64*b+ct(s)];for(int j=0;j<w;j++)u[c][j]|=f[j];}
   bool changed=false;for(int c=0;c<nc;c++)for(int b=0;b<w;b++){U y=z[c][b];
    for(int d:M[c]){if(!y)break;y&=u[d][b];}
    changed|=y!=z[c][b];z[c][b]=y;}
   if(!changed){if(!ranks)hist.push_back(move(z));return hist;}
  }
 }
};
map<pair<bool,int>,vector<H>> roots;
map<pair<bool,H>,vector<unsigned char>> base;
using O=pair<int,int>;
map<O,vector<O>> orbits;
vector<O> orient(int d,int P){
 O key={d,P};if(orbits.count(key))return orbits[key];
 I p={0,1,2,3},a=adj({0,1,2+(d&1),5+(d&2)});set<O> out;
 do{
  bool good=true;for(int i=0;i<4;i++)if(!(a[p[i]]>>p[(i+1)%4]&1))good=false;
  if(!good)continue;
  int dd=((a[p[0]]>>p[2])&1)+2*((a[p[1]]>>p[3])&1),q=0;
  for(int s=1;s<16;s++)if(cat[s]&P){int t=0;for(int i=0;i<4;i++)if(s>>p[i]&1)t|=1<<i;q|=cat[t];}
  out.insert({dd,q});
 }while(next_permutation(p.begin(),p.end()));
 return orbits[key]=vector<O>(out.begin(),out.end());
}
int nodes,cap,depthstop;long long work[5]={};Clock::time_point deadline,stop;
enum Result{CLOSED,DEPTH,BUDGET,CANDIDATE};
// At each node choose the narrower of two exhaustive disjunctions:
// a compulsory square mask not yet present, or a reply to a legal cop move.
Result dfs(Arena&B,int P,const R&r,bool nr,int depth){
 if(nodes>=cap||Clock::now()>=stop)return BUDGET;
 ++nodes;++work[0];auto g=B.game(P,r,nr);if(g.empty()){++work[1];return CLOSED;}
 auto hist=B.game(0,{},false,true,true);
 if(sizebits(hist.back()[0])){
  long long p6=0;for(int i=0;i<B.n;i++)p6+=pcount(B.a,i,1<<i,1);
  printf("COUNTEREXAMPLE rows");for(int t:B.h)printf(" %d",t);printf(" oriented P6=%lld actual three-cop round totals",p6);
  for(auto&m:hist){long long s=0;for(auto&f:m)s+=sizebits(f);printf(" %lld",s);}
  int mn=1<<20;for(auto&f:hist.back())mn=min(mn,sizebits(f));printf(" min fiber=%d\n",mn);fflush(stdout);return CANDIDATE;
 }
 if(!depth)return DEPTH;
 const Mat&W=g.back();I best;int target=-1;bool picked=false;
 for(int s=1;s<16;s++)if(P&cat[s]){
  bool present=false;for(int v=4;v<B.n;v++)if((B.h[v]&15)==s)present=true;
  if(present)continue;I opts;
  for(int j=0;j<(int)B.T.size();j++)if((B.T[j]&15)==s)opts.push_back(B.n+j);
  if(opts.empty()){++work[2];return CLOSED;}
  if(!picked||opts.size()<best.size()){picked=true;best=move(opts);target=-1;}
 }
 for(auto [c,v]:r){
  int ci=B.ix.at(c),rank=0;while(has(hist[rank][ci],v))++rank;
  if(!rank)abort();
  for(int d:B.M[ci]){
   bool actual=false;for(int b=0;b<B.w;b++)if(B.N[v][b]&hist[rank-1][d][b])actual=true;
   if(actual)continue;V f(B.w);for(int b=0;b<B.w;b++)f[b]=W[d][b]&B.N[v][b];
   int sz=sizebits(f);if(!sz)abort();
   if(picked&&sz>=(int)best.size())continue;
   bool known=false;for(auto [e,u]:r)if(e==B.cops[d]&&has(f,u))known=true;
   if(known)continue;picked=true;best=list(f);target=d;
  }
 }
 if(!picked)abort();++work[target<0?3:4];
 // A child is closed only if every existing and every fresh reply closes.
 for(int v:best){
  if(nodes>=cap||Clock::now()>=stop)return BUDGET;
  R rr=r;if(target>=0)rr.push_back({B.cops[target],min(v,B.n)});
  Result st;
  if(v<B.n)st=dfs(B,P,rr,nr,depth-1);
  else{H h=B.h;h.push_back(B.T[v-B.n]);Arena b(h,P,&B.T);st=dfs(b,P,rr,nr,depth-1);}
  if(st!=CLOSED)return st;
 }
 return CLOSED;
}
void addroot(bool rain,int d,I s){
 H h={0,1,2+(d&1),5+(d&2),1,18};h.insert(h.end(),s.begin(),s.end());
 roots[{rain,d}].push_back(h);
}
int main(){
 tables();deadline=Clock::now()+chrono::seconds(237);
 for(int d=0;d<4;d++)addroot(true,d,{52,120});
 for(I s:vector<I>{{52,56},{20,120},{20,24,40},{20,120,40},{52,56,56},{20,24,104},{52,56,104},{20,120,120},{52,56,184},{20,120,248}})addroot(false,0,s);
 for(I s:vector<I>{{52,56},{20,120},{52,56,56},{52,88,56},{20,24,104},{52,56,104},{52,88,104},{20,120,104},{20,24,120},{20,120,120},{52,56,184},{20,120,248}})addroot(false,3,s);
 // (20,120) is the reflection of the equal-reply (52,56) seed.
 // With a nonsymmetric fixed palette these must not be identified.
 for(auto &[key,hs]:roots)for(auto &h:hs){
  Arena b(h,all);auto &ans=base[{key.first,h}];ans.resize(all+1);
  for(int p=0;p<=all;p++)if(wt(p)==5||wt(p)==6)ans[p]=!b.game(p,initial(h),!key.first).empty();
 }
 struct Task{bool rain;int diag,P;I sizes;vector<pair<O,vector<H>>> choices;};
 vector<Task> jobs;
 for(int k:{5,6})for(bool rain:{true,false})for(int d:{0,1,3}){
  int tested=0,surv=0;for(int p=0;p<=all;p++)if(wt(p)==k){
   auto os=orient(d,p);if(os[0]!=O(d,p))continue;++tested;Task job={rain,d,p,{},{}};
   for(auto [dd,q]:os){
    vector<H> hs;for(auto&h:roots[{rain,dd}])if(base[{rain,h}][q])hs.push_back(h);
    job.choices.push_back({{dd,q},hs});
   }
   stable_sort(job.choices.begin(),job.choices.end(),[](auto&a,auto&b){return a.second.size()<b.second.size();});
   if(!job.choices[0].second.empty()){++surv;jobs.push_back(job);}
  }
  printf("corrected root test: extra=%d rainbow=%d diagonals=%d tested=%d survive=%d\n",k,rain,d,tested,surv);
 }
 fflush(stdout);
 map<tuple<bool,int,int>,array<int,4>> cnt;
 for(auto &j:jobs){
  auto [o,hs]=j.choices.front();auto [d,q]=o;int total=0;Result final=CLOSED;
  stop=min(deadline,Clock::now()+chrono::seconds(9));
  for(auto &h:hs){nodes=0;cap=500;Arena b(h,q);final=dfs(b,q,initial(h),!j.rain,6);total+=nodes;if(final!=CLOSED)break;}
  cnt[{j.rain,j.diag,wt(j.P)}][final]++;
  printf("case rainbow=%d diagonal=%d masks=",j.rain,j.diag);for(int s=1;s<16;s++)if(cat[s]&j.P)printf("%d,",s);
  printf(" roots=%zu nodes=%d %s\n",hs.size(),total,vector<const char*>{"CLOSED","DEPTH","BUDGET","CANDIDATE"}[final]);fflush(stdout);
 }
 printf("work nodes=%lld relaxed losses=%lld absent compulsory mask=%lld mask splits=%lld move splits=%lld\n",work[0],work[1],work[2],work[3],work[4]);
}
'''
with TemporaryDirectory() as td:
    path=Path(td)
    (path/'run.cpp').write_text(src)
    subprocess.run(['c++','-O3','-std=c++17',str(path/'run.cpp'),'-o',str(path/'run')],check=True)
    subprocess.run([str(path/'run')],check=True)
```
