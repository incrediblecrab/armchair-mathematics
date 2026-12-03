```python
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess

src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <map>
#include <vector>
using namespace std;
using U=uint32_t; using W=uint64_t; using P=array<int,5>;
using Clock=chrono::steady_clock;
int pc(U x){return __builtin_popcount(x);}
vector<pair<U,int>> orbits(){
 vector<char> seen(1u<<25);vector<pair<U,int>> out;
 for(U h=127;h<(1u<<25);){
  U s=((1u<<25)-1)^h;
  if(!seen[s]){
   vector<U> st={s};seen[s]=1;int n=0;
   while(st.size()){
    U x=st.back();st.pop_back();++n;
    auto put=[&](U y){if(!seen[y]){seen[y]=1;st.push_back(y);}};
    for(int i=0;i<3;i++){
     U t=((x>>(5*i))^(x>>(5*i+5)))&31;put(x^(t<<(5*i))^(t<<(5*i+5)));
     t=((x>>i)^(x>>(i+1)))&0x108421u;put(x^(t<<i)^(t<<(i+1)));
    }
    U y=0;for(int i=0;i<25;i++)y|=((x>>i)&1u)<<(5*(i%5)+i/5);put(y);
   }out.push_back({s,n});
  }U t=h&-h,z=h+t;h=z+(((h^z)/t)>>2);
 }
 int n=0;for(auto p:out)n+=p.second;assert(n==480700);return out;
}
// Units are q/2: target 12, fifth margin even, first four of equal parity.
struct Bank{
 vector<P> m;vector<array<unsigned char,32>> sums;
 W keep[32][13][5]={};
 Bank(){
  for(int a=0;a<=12;a++)for(int b=a%2;b<=12-a;b+=2)
   for(int c=a%2;c<=12-a-b;c+=2)for(int d=a%2;d<=12-a-b-c;d+=2){
    int e=12-a-b-c-d;if(e%2==0)m.push_back({a,b,c,d,e});
   }
  assert(m.size()==280);
  stable_sort(m.begin(),m.end(),[](P x,P y){
   int v=0;for(int i=0;i<5;i++)v+=x[i]*x[i]-y[i]*y[i];return v<0;
  });
  for(int h=0;h<(int)m.size();h++){
   array<unsigned char,32> v={};
   for(int i=1;i<32;i++)v[i]=v[i&(i-1)]+m[h][__builtin_ctz(i)];
   sums.push_back(v);
   for(int j=0;j<32;j++)for(int a=v[j];a<=12;a++)keep[j][a][h/64]|=1ull<<(h%64);
  }
 }
} bank;
int js[]={1,2,4,8,16,30,29,27,23,15,3,5,6,9,10,12,17,18,20,24,7,11,13,14,19,21,22,25,26,28};
struct Search{
 int idx[32][32],nr,K,neg[1600],sz[1600],idcell[25];
 U supp;vector<U> masks;vector<unsigned char> dist,root;
 int scale,base,unit,hi,total,limit,nodes=0,stuck=0,maxdepth=0;
 Search(U s,int mode,int lim):supp(s),limit(lim){
  if(mode==0){scale=8;base=1;unit=1;hi=14;total=168;}
  else{scale=4;base=1;unit=2;hi=3;total=33;}
  map<U,int> ids;
  auto id=[&](U x){auto it=ids.find(x);if(it!=ids.end())return it->second;
   int t=masks.size();masks.push_back(x);return ids[x]=t;};
  for(int i=0;i<32;i++)for(int j=0;j<32;j++){
   U t=0;for(int k=0;k<5;k++)if(i>>k&1)t|=U(j)<<(5*k);idx[i][j]=id(t&s);
  }
  nr=masks.size();for(int i=0;i<nr;i++)id(s^masks[i]);K=masks.size();assert(K<=1600);
  for(int i=0;i<25;i++)if(s>>i&1)idcell[i]=ids.at(1u<<i);
  root.resize(K);dist.resize(K*K);
  for(int i=0;i<K;i++){
   sz[i]=pc(masks[i]);neg[i]=ids.at(s^masks[i]);root[i]=max(0,total-hi*(18-sz[i]));
   for(int j=0;j<K;j++)dist[i*K+j]=hi*pc(masks[i]&~masks[j]);
  }
 }
 bool findpair(const int*lo,const int*up,int slack,int &a,int &b){
  unsigned char z[32][32];
  for(int i=1;i<32;i++)for(int j=0;j<32;j++){
   int s=idx[i][j];z[i][j]=min(12,min(lo[s]+slack,up[s])/scale);
  }
  for(int h=0;h<280;h++){
   auto &v=bank.sums[h];bool ok=true;
   for(int i=1;i<32;i++)if(v[i]>z[i][31]){ok=false;break;}if(!ok)continue;
   unsigned char u[32];fill(u,u+32,12);
   for(int i=1;i<32;i++){
    int k=12-v[i];if(k==12)continue;
    for(int j=0;j<32;j++)u[j]=min<int>(u[j],z[i][j]+k);
   }
   W bits[5]={~0ull,~0ull,~0ull,~0ull,~0ull};
   for(int j:js){
    const W* row=bank.keep[j][u[j]];W any=0;
    for(int t=0;t<5;t++){bits[t]&=row[t];any|=bits[t];}
    if(!any){ok=false;break;}
   }
   if(ok){int t=0;while(!bits[t])++t;a=h;b=64*t+__builtin_ctzll(bits[t]);return true;}
  }return false;
 }
 bool tighten(vector<unsigned char>&L,int a,int v){
  if(v<=L[a])return true;
  if(v+L[neg[a]]>total || v>hi*sz[a])return false;
  auto d=&dist[a*K];
  for(int b=0;b<K;b++)L[b]=max<int>(L[b],v-d[b]);
  for(int b=0;b<K;b++)if(L[b]+L[neg[b]]>total)return false;
  return true;
 }
 bool dfs(const vector<unsigned char>&L,int depth){
  if(++nodes>limit)return false;maxdepth=max(maxdepth,depth);
  int lo[1600],up[1600];
  for(int s=0;s<nr;s++){
   lo[s]=base*sz[s]+unit*L[s];
   up[s]=base*sz[s]+unit*min(hi*sz[s],total-L[neg[s]]);
  }
  int a,b;if(findpair(lo,up,0,a,b))return true;
  int slack=1;while(!findpair(lo,up,slack,a,b)){
   if(slack>=scale*12){++stuck;return false;}slack*=2;
  }
  int cut=-1,need=0,score=-1000000;
  for(int i=1;i<32;i++)for(int j=1;j<32;j++){
   int s=idx[i][j],req=scale*(int(bank.sums[a][i])+bank.sums[b][j]-12);
   if(req<=lo[s])continue;assert(req<=up[s]);
   int t=(req-base*sz[s]+unit-1)/unit;
   int balance=min(t-L[s],total-L[neg[s]]-t+1);
   int val=20*(req-lo[s])+balance;
   if(val>score)score=val,cut=s,need=t;
  }
  assert(cut>=0);
  auto child=L;
  if(tighten(child,neg[cut],total-need+1)&&!dfs(child,depth+1))return false;
  child=L;return !tighten(child,cut,need)||dfs(child,depth+1);
 }
};
int main(){
 auto oo=orbits();int N=oo.size();printf("orbits %d\n",N);
 for(int mode=0;mode<2;mode++){
  auto t0=Clock::now();vector<char> done(N);
  int proved=0,weight=0;long long ns=0;
  for(int lim:{63,511,4095,65535}){
   int tried=0,stuck=0,budget=0,maxnodes=0,depth=0;
   for(int j=0;j<N;j++){
    if(chrono::duration<double>(Clock::now()-t0).count()>124)break;
    int h=(j*337)%N;if(done[h])continue;
    auto [s,w]=oo[h];Search x(s,mode,lim);++tried;
    if(x.dfs(x.root,0)){done[h]=1;++proved;weight+=w;maxnodes=max(maxnodes,x.nodes);}
    else if(x.stuck)++stuck;else ++budget;
    ns+=x.nodes;depth=max(depth,x.maxdepth);
   }
   printf("mode=%s limit=%d tried=%d cumulative_orbits=%d weight=%d stuck=%d budget=%d max_finished_nodes=%d depth=%d cumulative_nodes=%lld seconds=%.2f\n",
    mode?"even-lift":"all-untwisted",lim,tried,proved,weight,stuck,budget,maxnodes,depth,ns,chrono::duration<double>(Clock::now()-t0).count());
   fflush(stdout);
   if(proved==N||chrono::duration<double>(Clock::now()-t0).count()>124)break;
  }
  printf("first remaining orbit ids:");int cnt=0;
  for(int h=0;h<N&&cnt<20;h++)if(!done[h]){printf(" %d:%x",h,oo[h].first);++cnt;}puts("");fflush(stdout);
 }
}
'''
with TemporaryDirectory(prefix="egz18_") as d:
    p=Path(d)/"search.cpp"
    p.write_text(src)
    exe=p.with_suffix("")
    subprocess.run(["g++","-O3","-march=native","-std=c++17",str(p),"-o",str(exe)],check=True)
    subprocess.run([str(exe)],check=True,timeout=277)
```
