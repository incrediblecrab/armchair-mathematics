```python
from tempfile import TemporaryDirectory
from pathlib import Path
import subprocess

# Conditional Melchior test: fix the actual retained subset of one color,
# average only over the other color. Do not assume that pencils of the
# same multiplicity have the same owner.
src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <vector>
using namespace std;
using V=vector<int>;using A=array<int,12>;using ll=long long;
int pc(int x){return __builtin_popcount(x);}int lo(int x){return __builtin_ctz(x);}
int C(int n,int k){if(k<0||k>n)return 0;int t=1;for(int i=1;i<=k;i++)t=t*(n-i+1)/i;return t;}
int M(int k){return k>=2?3-k:0;}
V canon(int n,const V&e,A c){
 const int pr[]={2,3,5,7,11,13,17,19,23,29,31,37};
 for(;;){
  array<vector<ll>,12>s;A o{},d{};
  for(int i=0;i<n;i++){o[i]=i;s[i]={c[i]};}
  for(int m:e){ll v=1;for(int t=m;t;t&=t-1)v*=pr[c[lo(t)]];
   for(int t=m;t;t&=t-1)s[lo(t)].push_back(v);}
  for(int i=0;i<n;i++)sort(s[i].begin()+1,s[i].end());
  sort(o.begin(),o.begin()+n,[&](int i,int j){return s[i]<s[j];});
  int k=0;for(int i=0;i<n;i++){if(i&&s[o[i]]!=s[o[i-1]])k++;d[o[i]]=k;}
  if(k==n-1){V r;for(int m:e){int q=0;for(int t=m;t;t&=t-1)q|=1<<d[lo(t)];r.push_back(q);}
   sort(r.begin(),r.end());return r;}
  if(d==c)break;c=d;
 }
 A z{};for(int i=0;i<n;i++)z[c[i]]++;
 int k=-1;for(int i=0;i<n;i++)if(z[i]>1&&(k<0||z[i]<z[k]))k=i;
 V best,tr;bool first=true;
 for(int i=0;i<n;i++)if(c[i]==k){bool skip=false;
  for(int j:tr){bool t=true;int q=(1<<i)|(1<<j);
   for(int m:e)if(pc(m&q)==1&&!binary_search(e.begin(),e.end(),m^q)){t=false;break;}
   if(t){skip=true;break;}}
  if(skip)continue;tr.push_back(i);A d{};
  for(int j=0;j<n;j++)d[j]=c[j]+(c[j]>k||j==i);
  V r=canon(n,e,d);if(first||r<best){best=r;first=false;}
 }return best;
}
struct S{
 int n,all;V e,l;array<V,12> thru;A h{},d{};
 S(int nn,V ee):n(nn),all((1<<n)-1),e(ee),l(e){A a{};
  for(int m:e)for(int t=m;t;t&=t-1){int i=lo(t);a[i]|=m;h[i]++;}
  for(int i=0;i<n;i++)for(int j=0;j<i;j++)if(!(a[i]>>j&1))l.push_back((1<<i)|(1<<j));
  for(int m:l)for(int t=m;t;t&=t-1){thru[lo(t)].push_back(m);d[lo(t)]++;}
 }
 bool mel(){for(int t=7;t<=all;t++)if(pc(t)>=3){int v=0;
  for(int m:l){if((m&t)==t){v=3;break;}int k=pc(m&t);if(k>=2)v+=3-k;}
  if(v<3)return false;}return true;}
 V ext(const V&v){V r;for(int m:e)if(find(v.begin(),v.end(),m)==v.end())r.push_back(m);
  for(int m:v)r.push_back(m|(1<<n));sort(r.begin(),r.end());return r;}
 template<class F> void go(int t,V&v,int lim,F&f){
  if(!t||(int)v.size()==lim){f(v);return;}go(t&(t-1),v,lim,f);
  for(int m:thru[lo(t)])if((m&t)==m){v.push_back(m);go(t^m,v,lim,f);v.pop_back();}
 }
};
using Sig=pair<V,V>;
struct Obj{V e,P,F,cap;int n;};
vector<Obj> objs[11];
map<Sig,V> groups[11];
void generate(){
 set<V> level{V{}};
 for(int n=2;n<=9;n++){
  set<V> next,seen;
  for(auto&e:level){
   S s(n,e);V v;int b=17-n;
   if(n>=8&&*max_element(s.d.begin(),s.d.begin()+n)<=b-1&&s.mel()){
    int need=0;for(int i=0;i<n;i++)if(s.d[i]>b-2)need|=1<<i;
    auto f=[&](const V&v){int u=0;for(int m:v)u|=m;
     if((need&~u)||(int)(s.l.size()-v.size())<b)return;
     A c{};c[n]=1;V key=canon(n+1,s.ext(v),c);
     if(!seen.insert(key).second)return;
     S pt(n+1,key);if(!pt.mel())return;
     Obj x;Sig sig;x.e=key;x.n=n;
     for(int m:pt.l)if(m>>n){x.P.push_back(m^(1<<n));sig.first.push_back(pc(m)-1);}
       else{x.F.push_back(m);sig.second.push_back(pc(m));}
     for(int i=0;i<n;i++)x.cap.push_back(b+1-pt.d[i]);
     for(auto*p:{&sig.first,&sig.second})sort(p->rbegin(),p->rend());
     groups[n][sig].push_back(objs[n].size());objs[n].push_back(move(x));
    };s.go(s.all,v,n,f);
   }
   if(n<9){auto f=[&](const V&v){int g=0;for(int m:v)if(pc(m)==2)g|=m;
    for(int i=0;i<n;i++)if(s.h[i]+((g>>i)&1)<(int)v.size())return;
    next.insert(canon(n+1,s.ext(v),A{}));};
    s.go(s.all,v,1+*min_element(s.h.begin(),s.h.begin()+n),f);}
  }level.swap(next);
 }
}
using T=array<int,3>;
vector<T> tests;
map<T,V> mucache;
const V& mu(int r,int s,int e){
 T key={r,s,e};auto it=mucache.find(key);if(it!=mucache.end())return it->second;
 V z;for(auto[i,j,p]:tests){
  int w=0;for(int u=0;u<=min(r,i);u++)for(int v=0;v<=min(s,j);v++)
   w+=C(r,u)*C(8-r,i-u)*C(s,v)*C(9-s,j-v)*M(u+v+e*p);
  z.push_back(w);
 }return mucache.emplace(key,move(z)).first->second;
}
map<Sig,V> table(int n){
 map<Sig,V> out;for(auto&[s,ids]:groups[n]){
  V z(tests.size());auto add=[&](int k,int l,int e,int times){
   auto&t=n==8?mu(k,l,e):mu(l,k,e);for(int i=0;i<(int)t.size();i++)z[i]+=times*t[i];};
  for(int k:s.first)add(k,0,1,1);
  for(int k:s.second){add(k,1,0,1);add(1,1,0,-k);}
  out[s]=move(z);
 }return out;
}
struct Profile{
 int n,b,all,num=1;
 V key,count,kinds,weight,qty,order;
 vector<A> cost,onecost,bound;
 vector<V> candidates;
 vector<signed char> memo;
 V sums{0},masks{0};
 Profile(const Obj& x,const Sig& y):n(x.n),b(17-n),all((1<<n)-1){
  A mult{};
  for(int k:y.second)mult[k]++;
  for(int k=2;k<=b;k++)if(mult[k]){key.push_back(num);count.push_back(mult[k]);kinds.push_back(k);num*=1+mult[k];}
  weight.resize(num);qty.resize(num);cost.resize(num);onecost.resize(num);
  for(int u=1;u<num;u++)for(int l=0;l<(int)key.size();l++){
   int m=(u/key[l])%(count[l]+1),k=kinds[l];weight[u]+=m*k;qty[u]+=m;
   for(int j=1;j<=b;j++){
    for(int v=2;v<=min(k,j);v++)cost[u][j]+=m*(v+1)*C(k,v)*C(b-k,j-v);
    // Rank-two correction if exactly one fixed-color point is retained.
    if(j>=2)onecost[u][j]+=m*(j+1)*C(k,j);
   }
  }
  bound.resize(all+1);memo.assign((all+1)*num,-1);
  for(int u=1;u<=all;u++){
   int i=pc(u);
   for(int j=1;j<=b;j++){
    int den=C(b,j),inc=C(b-1,j-1),best=1<<29;
    for(int p=0;p<=1;p++){
     if(!p && i+j<=2)continue;
     int t=(i*j-3)*den;
     for(int m:x.P)t+=den*M(pc(u&m)+p);
     for(int k:y.first)for(int v=0;v<=min(k,j);v++)t+=C(k,v)*C(b-k,j-v)*M(v+p);
     for(int m:x.F){int h=pc(m&u);t+=den*M(h);
      if(h>=2){t-=inc*(h+1);
       if(!p&&j==1&&h==i)t+=(i+1); // only its actual owner is collinear
      }
     }
     for(int k:y.second)for(int v=2;v<=min(k,j);v++)t+=C(k,v)*C(b-k,j-v)*M(v);
     if(!p && i==1){ // separate p=0 bound; its rank-two correction depends on owner
      // Store separately by recomputing from p=1 via an offset below.
      if(j>=2){if(!single0.size())single0.resize(all+1);single0[u][j]=t;}
      continue;
     }
     best=min(best,t);
    }
    bound[u][j]=best;
   }
  }
  candidates.resize(n);
  for(int i=0;i<n;i++){
   for(int w=1;w<num;w++)if(weight[w]<=x.cap[i]&&qty[num-1-w]>=n-1&&okay(1<<i,w))
    candidates[i].push_back(w);
   order.push_back(i);
  }
  sort(order.begin(),order.end(),[&](int i,int j){return candidates[i].size()<candidates[j].size();});
 }
 vector<A> single0;
 bool direct(int u,int w){
  if(!u)return true;
  for(int j=1;j<=b;j++){
   if(cost[w][j]>bound[u][j])return false;
   if(pc(u)==1&&j>=2&&cost[w][j]-onecost[w][j]>single0[u][j])return false;
  }return true;
 }
 bool okay(int u,int w){
  auto& v=memo[u*num+w];
  if(v==-1)v=direct(u,w)&&direct(all^u,num-1-w);
  return v;
 }
 bool le(int u,int v){
  for(int l=0;l<(int)key.size();l++)if((u/key[l])%(count[l]+1)>(v/key[l])%(count[l]+1))return false;
  return true;
 }
 bool dfs(int depth,int left){
  if(depth==n)return !left;
  int i=order[depth],bit=1<<i;
  for(int w:candidates[i]){
   if(!le(w,left)||qty[left-w]<n-depth-1||(depth+1==n&&w!=left))continue;
   bool good=true;int len=sums.size();
   for(int t=0;t<len;t++)if(!okay(masks[t]|bit,sums[t]+w)){good=false;break;}
   if(!good)continue;
   for(int t=0;t<len;t++){sums.push_back(sums[t]+w);masks.push_back(masks[t]|bit);}
   if(dfs(depth+1,left-w))return true;
   sums.resize(len);masks.resize(len);
  }return false;
 }
 bool feasible(){return okay(all,num-1)&&dfs(0,num-1);}
};
int main(){
 generate();cerr<<"generated "<<objs[8].size()<<" "<<objs[9].size()<<endl;
 for(int i=1;i<=8;i++)for(int j=1;j<=9;j++)for(int p=0;p<=1;p++)if(p||min(i,j)>=2)tests.push_back({i,j,p});
 auto R=table(8),B=table(9);V bound;
 for(auto[i,j,p]:tests)bound.push_back(3*C(8,i)*C(9,j)-72*mu(1,1,0)[bound.size()]);
 ll raw=0,one=0,both=0;
 map<pair<int,Sig>,bool> cache[11];map<pair<int,int>,int> counts;
 vector<pair<int,int>> pairs;
 for(auto&[r,t]:R)for(auto&[s,v]:B){
  bool ok=true;for(int k=0;k<(int)t.size();k++)if(t[k]+v[k]<bound[k]){ok=false;break;}
  if(!ok)continue;
  for(int i:groups[8][r])for(int j:groups[9][s]){
   ++raw;auto test=[&](int n,int u,const Sig& sig){
    auto key=make_pair(u,sig);auto it=cache[n].find(key);if(it!=cache[n].end())return it->second;
    bool y=Profile(objs[n][u],sig).feasible();return cache[n][key]=y;
   };
   if(!test(8,i,s))continue;++one;
   if(!test(9,j,r))continue;++both;counts[{r.first[0],s.first[0]}]++;pairs.emplace_back(i,j);
  }
 }
 cout<<"averaged, conditional red, conditional both: "<<raw<<" "<<one<<" "<<both<<endl;
 for(auto&[k,v]:counts)cout<<k.first<<","<<k.second<<":"<<v<<" ";cout<<endl;
 if(pairs.size()<=100){
  set<int>x,y;for(auto[i,j]:pairs){x.insert(i);y.insert(j);}
  for(auto&[n,z]:vector<pair<int,set<int>>>{{8,x},{9,y}})for(int i:z){
   cout<<"S "<<n<<" "<<i;for(int m:objs[n][i].e)cout<<" "<<m;cout<<"\n";
  }
  for(auto[i,j]:pairs)cout<<"P "<<i<<" "<<j<<"\n";
 }
}
'''
with TemporaryDirectory() as d:
    p=Path(d)
    (p/"w.cpp").write_text(src)
    subprocess.run(["c++","-O3","-std=c++17","w.cpp","-o","w"],cwd=p,check=True)
    subprocess.run(["./w"],cwd=p,timeout=265,check=True)
```
