```python
# Self-contained: enumerate one-color incidence systems including the marked
# point p, then impose local crossing budgets before attempting sweep orders.
from tempfile import TemporaryDirectory
from pathlib import Path
import subprocess

source = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <string>
#include <vector>
using namespace std;
using V=vector<int>;
using A=array<int,12>;
int pop(int x){return __builtin_popcount((unsigned)x);}
int lo(int x){return __builtin_ctz((unsigned)x);}
int C(int n,int k){if(k<0||k>n)return 0;int x=1;for(int i=1;i<=k;i++)x=x*(n-i+1)/i;return x;}
struct Sys{
 int n,all;V rich,lines;array<V,12> thru;A deg{},heavy{};
 Sys(int n,const V&e):n(n),all((1<<n)-1),rich(e),lines(e){
  A used{};
  for(int m:e)for(int t=m;t;t&=t-1){int i=lo(t);used[i]|=m;heavy[i]++;}
  for(int i=0;i<n;i++)for(int j=0;j<i;j++)if(!(used[i]>>j&1))lines.push_back((1<<i)|(1<<j));
  for(int m:lines)for(int t=m;t;t&=t-1){deg[lo(t)]++;thru[lo(t)].push_back(m);}
 }
 template<class F> void match(int rest,V&v,int limit,F&f)const{
  if(!rest||(int)v.size()==limit){f(v);return;}
  match(rest&(rest-1),v,limit,f);
  for(int m:thru[lo(rest)])if((m&rest)==m){
   v.push_back(m);match(rest^m,v,limit,f);v.pop_back();
  }
 }
 V extend(const V&v)const{
  V z;for(int m:rich)if(find(v.begin(),v.end(),m)==v.end())z.push_back(m);
  for(int m:v)z.push_back(m|1<<n);
  sort(z.begin(),z.end());return z;
 }
 bool mel()const{
  for(int s=7;s<=all;s++)if(pop(s)>=3){
   int v=0;bool col=false;for(int m:lines){
    if((s&m)==s){col=true;break;}
    int k=pop(s&m);if(k>=2)v+=3-k;
   }
   if(!col&&v<3)return false;
  }return true;
 }
};
V canon(int n,const V&e,A c){
 static const int primes[]={2,3,5,7,11,13,17,19,23,29,31,37};
 for(;;){
  array<vector<long long>,12> sig;A ord{},d{};
  for(int i=0;i<n;i++){sig[i].push_back(c[i]);ord[i]=i;}
  for(int m:e){
   long long u=1;for(int t=m;t;t&=t-1)u*=primes[c[lo(t)]];
   for(int t=m;t;t&=t-1)sig[lo(t)].push_back(u);
  }
  for(int i=0;i<n;i++)sort(sig[i].begin()+1,sig[i].end());
  sort(ord.begin(),ord.begin()+n,[&](int i,int j){return sig[i]<sig[j];});
  int k=0;
  for(int i=0;i<n;i++){if(i&&sig[ord[i]]!=sig[ord[i-1]])k++;d[ord[i]]=k;}
  if(k==n-1){
   V a;for(int m:e){int z=0;for(int t=m;t;t&=t-1)z|=1<<d[lo(t)];a.push_back(z);}
   sort(a.begin(),a.end());return a;
  }
  if(c==d)break;
  c=d;
 }
 A sz{};for(int i=0;i<n;i++)sz[c[i]]++;
 int s=-1;for(int j=0;j<n;j++)if(sz[j]>1&&(s<0||sz[j]<sz[s]))s=j;
 V tried,best;bool first=true;
 for(int i=0;i<n;i++)if(c[i]==s){
  bool skip=false;
  for(int j:tried){
   bool twin=true;int b=(1<<i)|(1<<j);
   for(int m:e)if(pop(m&b)==1&&!binary_search(e.begin(),e.end(),m^b)){twin=false;break;}
   if(twin){skip=true;break;}
  }
  if(skip)continue;
  tried.push_back(i);A d{};for(int j=0;j<n;j++)d[j]=c[j]+(c[j]>s||j==i);
  V a=canon(n,e,d);if(first||a<best){best=move(a);first=false;}
 }
 return best;
}
struct Info{V par,fin,cap;bool operator<(const Info&o)const{
 return tie(par,fin,cap)<tie(o.par,o.fin,o.cap);
}};
map<Info,int> types[11];
void marked(int n,const set<V>&level){
 int b=17-n;set<V> seen;int mono=0;
 for(auto&e:level){
  Sys s(n,e);
  if(*max_element(s.deg.begin(),s.deg.begin()+n)>b-1 || !s.mel())continue;
  mono++;int need=0;
  for(int i=0;i<n;i++)if(s.deg[i]>b-2)need|=1<<i;
  V v;
  auto visit=[&](const V&v){
   int used=0;for(int m:v)used|=m;
   if(need&~used || (int)(s.lines.size()-v.size())<b)return;
   A mark{};mark[n]=1;V key=canon(n+1,s.extend(v),mark);
   if(!seen.insert(key).second)return;
   Sys pointed(n+1,key);
   if(!pointed.mel())return;
   Info obj;
   for(int m:pointed.lines){
    if(m>>n)obj.par.push_back(pop(m)-1);else obj.fin.push_back(pop(m));
   }
   for(int i=0;i<n;i++)obj.cap.push_back(b-(pointed.deg[i]-1));
   for(V* a:{&obj.par,&obj.fin,&obj.cap})sort(a->rbegin(),a->rend());
   assert(obj.cap.back()>=2);
   types[n][obj]++;
  };
  s.match(s.all,v,n,visit);
 }
 long long count=0;for(auto&kv:types[n])count+=kv.second;
 cout<<"n "<<n<<" unmarked "<<level.size()<<" degree+monoMel "<<mono<<" marked "<<count<<" signatures "<<types[n].size()<<endl;
}
bool fit0(const V&items,int i,V&cap,int empty,int touched){
 if((int)items.size()-i<empty)return false;
 if(i==(int)items.size())return !empty;
 set<pair<int,int>> tried;
 for(int j=0;j<(int)cap.size();j++)if(cap[j]>=items[i]){
  int used=touched>>j&1;
  if(!tried.emplace(cap[j],used).second)continue;
  cap[j]-=items[i];
  bool ok=fit0(items,i+1,cap,empty-!used,touched|(1<<j));
  cap[j]+=items[i];if(ok)return true;
 }
 return false;
}
map<pair<V,V>,bool> cacheFit;
bool fit(const V&items,const V&cap){
 if(items.size()<cap.size()||accumulate(items.begin(),items.end(),0)>accumulate(cap.begin(),cap.end(),0))return false;
 auto key=make_pair(items,cap);auto it=cacheFit.find(key);if(it!=cacheFit.end())return it->second;
 V c=cap;return cacheFit[key]=fit0(items,0,c,c.size(),0);
}
using ll=long long;
int mel(int k){return k>=2?3-k:0;}
using T=array<int,3>;
map<array<int,7>,ll> cacheMu;
ll mu(int a,int b,int r,int s,int i,int j,int p){
 array<int,7> key={a,b,r,s,i,j,p};auto it=cacheMu.find(key);if(it!=cacheMu.end())return it->second;
 ll v=0;for(int u=0;u<=min(r,i);u++)for(int w=0;w<=min(s,j);w++)
 v+=(ll)C(r,u)*C(a-r,i-u)*C(s,w)*C(b-s,j-w)*mel(u+w+p);
 return cacheMu[key]=v;
}
void joint(int a,int b){
 vector<T> tests;
 for(int i=1;i<=a;i++)for(int j=1;j<=b;j++)for(int p=0;p<=1;p++)if(p||min(i,j)>=2)tests.push_back({i,j,p});
 auto table=[&](int n,bool red){
  map<pair<V,V>,vector<ll>> cache;
  for(auto&kv:types[n]){
   auto&x=kv.first;auto key=make_pair(x.par,x.fin);
   if(cache.count(key))continue;
   vector<ll> t;
   for(T ijp:tests){
    auto[i,j,p]=ijp;
    auto f=[&](int k,int l,int e){return mu(a,b,red?k:l,red?l:k,i,j,e);};
    ll v=0;for(int k:x.par)v+=f(k,0,p);
    for(int k:x.fin)v+=f(k,1,0)-k*f(1,1,0);
    t.push_back(v);
   }cache[key]=move(t);
  }return cache;
 };
 auto R=table(a,true),B=table(b,false);vector<ll> bound;
 for(auto[i,j,p]:tests)bound.push_back(3LL*C(a,i)*C(b,j)-(ll)a*b*mu(a,b,1,1,i,j,0));
 set<pair<pair<V,V>,pair<V,V>>> good;
 for(auto&[r,t]:R)for(auto&[s,u]:B){
  bool ok=true;for(int k=0;k<(int)t.size();k++)if(t[k]+u[k]<bound[k]){ok=false;break;}
  if(ok)good.emplace(r,s);
 }
 ll avg=0,bin=0;int nk=0;map<pair<int,int>,ll> dist;
 for(auto&[x,c]:types[a])for(auto&[y,d]:types[b]){
  if(!good.count({{x.par,x.fin},{y.par,y.fin}}))continue;
  avg+=(ll)c*d;
  if(!fit(x.fin,y.cap)||!fit(y.fin,x.cap))continue;
  nk++;bin+=(ll)c*d;dist[{x.par.front(),y.par.front()}]+=(ll)c*d;
 }
 cout<<"type "<<a<<","<<b<<" mixed-averaged skeleton pairs "<<avg<<" after surjective crossing-bin packing "<<bin<<" signature pairs "<<nk<<endl;
 for(auto&[k,v]:dist)cout<<k.first<<","<<k.second<<":"<<v<<" ";cout<<endl;
}
int main(){
 set<V> level;level.insert(V{});
 for(int n=2;n<=10;n++){
  if(n>=7)marked(n,level);
  if(n==10)break;
  set<V> next;
  for(auto&e:level){
   Sys s(n,e);int k=1+*min_element(s.heavy.begin(),s.heavy.begin()+n);V v;
   auto f=[&](const V&v){
    int g=0;for(int m:v)if(pop(m)==2)g|=m;
    for(int j=0;j<n;j++)if(s.heavy[j]+((g>>j)&1)<(int)v.size())return;
    next.insert(canon(n+1,s.extend(v),A{}));
   };s.match(s.all,v,k,f);
  }
  level.swap(next);
 }
 joint(7,10);joint(8,9);
}
'''
with TemporaryDirectory() as d:
    p=Path(d)
    (p/"s.cpp").write_text(source)
    subprocess.run(["c++","-std=c++17","-O3","s.cpp","-o","s"],cwd=p,check=True)
    subprocess.run(["./s"],cwd=p,check=True,timeout=265)
```
