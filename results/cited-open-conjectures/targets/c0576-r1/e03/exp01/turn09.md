```python
from pathlib import Path
from tempfile import TemporaryDirectory
from subprocess import run, TimeoutExpired
from shutil import which
from time import monotonic

# General heavy-support test. For a fixed support, write V = a^3 -
# sum X_b - sum U_H - sum_light(1+3 delta), and P = C3(a-1) -
# sum A_b - sum W_H, with the local tables below. Optimize over every
# plane height, relaxing only compatibility between the remaining planes.
# No hypothesis about the position of the positive heights in X is needed.
cpp = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdlib>
#include <iostream>
#include <map>
#include <vector>
using namespace std;
using A=array<int,256>;
vector<int> pts,L,H,J[256],I[256],flats;
int a,M,K;
int card(int s){return __builtin_popcount((unsigned)s);}
bool sub(int x,int y){return (x&y)==x;}
int C2(int x){return x*(x-1)/2;}
int C3(int x){return x*(x-1)*(x-2)/6;}
long long nodes=0,seeds=0,surv=0;map<pair<int,int>,long long> dist;
int minV=999999,maxV=-999999;
int local(int h,const A &b){
 int v=0;
 for(int p:pts)if(h&p){
  int t=0;for(int q:pts)if(q!=p&&(h&q))t+=b[p|q];v=max(v,t);
 }
 if(card(h)==4)for(int l:J[h])v=max(v,b[l]+b[h^l]);
 return v;
}
int vol(const A&s){
 int v=a*a*a;for(int h:H)v-=s[h]*s[h]*s[h];
 for(int l:L){int b=s[l],k=I[l].size(),d=a+(k-1)*b;
  for(int h:I[l])d-=s[h];
  v+=(k-1)*b*b*b-3*d*b*b;
 }
 return v;
}
bool close(A &s){
 bool change;
 do{
  change=false;
  for(int h:H){
   int v=max(s[h],local(h,s));if(v>M)return false;
   change|=v>s[h];s[h]=v;
  }
  for(int l:L){
   int k=I[l].size(),t=-a;for(int h:I[l])t+=s[h];
   int v=max(s[l],(max(0,t)+k-2)/(k-1));
   if(v>M || (!sub(l,K)&&v>a-M))return false;
   change|=v>s[l];s[l]=v;
  }
 }while(change);
 int big=0,next=0;for(int l:L){int b=s[l];if(b>big){next=big;big=b;}else next=max(next,b);}
 if(big+next>=a)return false;
 for(int p:pts){
  int t=0;for(int l:L)if(l&p)t+=s[l];if(t>a)return false;
 }
 return vol(s)>0;
}
bool caps(const A &s,const A &B,A &cap){
 for(int h:H)cap[h]=M;
 for(int u:vector<int>{0,1,2,4,8,16,32,64,128}){
  int rem=a;A base{},req{},dp{};
  if(u)for(int p:pts)if(p!=u)rem-=s[p|u];
  if(rem<0)return false;
  vector<pair<int,int>> d;
  for(int t:flats)if(sub(u,t)){
   if(u)for(int p:pts)if((t&p)&&p!=u)base[t]+=s[p|u];
   int v=s[t]-base[t];
   if(v>0)d.push_back({t^u,v});
  }
  // 0/1 subset packing, indexed by available elements.
  for(auto [t,v]:d){
   int f=255^u^t;
   for(int z=f;;z=(z-1)&f){
    dp[z|t]=max(dp[z|t],dp[z]+v);
    if(!z)break;
   }
  }
  if(dp[255^u]>rem)return false;
  for(int h:H)if(sub(u,h))cap[h]=min(cap[h],base[h]+rem-dp[255^h]);
 }
 for(int l:L){
  int b=max(B[l],1),rem=a+(int(I[l].size())-1)*b;
  for(int h:I[l])rem-=s[h];
  for(int h:I[l])cap[h]=min(cap[h],s[h]+rem);
 }
 for(int h:H){
  for(int j:H)if(j!=h && card(j&h)==2)
   cap[h]=min(cap[h],a+max(B[h&j],1)-s[j]);
  if(cap[h]<s[h])return false;
 }
 return true;
}
using Table=vector<pair<int,int>>;
map<vector<int>,Table> memo;
Table options(int h,const A&s,const A&B,int top){
 vector<int> key{card(h),s[h],top};
 for(int l:J[h])key.push_back(B[l]?B[l]:(s[l]?-1:0));
 if(auto it=memo.find(key);it!=memo.end())return it->second;
 // Canonical local order is given by the numeric two-bit mask order;
 // it is the same after order-preserving relabelling of a plane.
 Table tab;vector<int> fr;
 for(int l:J[h])if(!s[l])fr.push_back(l);
 vector<int> lights(top+1,-999);
 A b=s;
 for(int t=0;t<(1<<(int)fr.size());t++){
  for(int i=0;i<(int)fr.size();i++)b[fr[i]]=(t>>i)&1;
  int m=local(h,b),n=0;for(int l:J[h])n+=b[l]==1;
  for(int c=max(m,s[h]);c<=top;c++)lights[c]=max(lights[c],n);
 }
 for(int c=s[h];c<=top;c++){
  int U=c*c*c-lights[c],W=C3(c);
  for(int l:J[h])if(B[l]){
   int y=B[l];U-=3*c*y*y-2*y*y*y;
   W-=C3(y)+(c-y)*C2(y);
  }
  tab.push_back({W,U});
 }
 return memo[key]=tab;
}
int upper(const A&s,const A&B){
 A cap{};if(!caps(s,B,cap))return -999999;
 int budget=a*a*a,need=C3(a-1)+1;
 for(int l:L){
  int b=B[l];if(b){
   budget-=3*a*b*b-2*b*b*b;
   need-=(a-b-1)*C2(b)+C3(b);
  }else if(s[l])budget--; // mandatory light line's global charge
 }
 vector<Table> tabs;int shift=0;
 for(int h:H){
  auto t=options(h,s,B,cap[h]);int w=t[0].first;
  for(auto [x,y]:t)w=min(w,x);
  for(auto &e:t)e.first-=w;
  shift+=w;tabs.push_back(t);
 }
 need=max(0,need-shift);
 vector<int>d(need+1,999999);d[0]=0;
 for(auto &t:tabs){
  vector<int>e(need+1,999999);
  for(int i=0;i<=need;i++)if(d[i]<999999)
   for(auto [w,u]:t){int j=min(need,i+w);e[j]=min(e[j],d[i]+u);}
  d.swap(e);
 }
 return budget-d[need];
}
void dfs(const A&s,A&B,int next,int n){
 nodes++;bool exact=true;
 for(int i=0;i<(int)L.size();i++)if(s[L[i]]>max(1,B[L[i]])){
  if(i<next)return;
  exact=false;
 }
 if(n&&exact){
  seeds++;int v=upper(s,B);
  if(v>0){surv++;minV=min(v,minV);maxV=max(v,maxV);
   int high=0;for(int l:L)high=max(high,B[l]);dist[{n,high}]++;
  }
 }
 for(int i=next;i<(int)L.size();i++){
  int l=L[i];
  for(int b=max(2,s[l]);b<=(sub(l,K)?M:min(M,a-M));b++){
   A t=s;t[l]=b;
   if(!close(t))continue;
   B[l]=b;dfs(t,B,i+1,n+1);B[l]=0;
  }
  if(s[l]>1 && !B[l])break;
 }
}
int main(int argc,char**argv){
 a=atoi(argv[1]);M=atoi(argv[2]);K=atoi(argv[3]);
 for(int p=1;p<256;p*=2)pts.push_back(p);
 for(int x:{17,34,68,136})for(int y:{17,34,68,136})
  if(x<y&&(x|y)!=85)H.push_back(x|y);
 for(int x=1;x<256;x++){
  if(card(x)==2)L.push_back(x);
  if(card(x)==3&&none_of(H.begin(),H.end(),[&](int h){return sub(x,h);}))H.push_back(x);
 }
 sort(H.begin(),H.end());
 for(int l:L)for(int h:H)if(sub(l,h)){J[h].push_back(l);I[l].push_back(h);}
 flats=L;flats.insert(flats.end(),H.begin(),H.end());
 A s{},B{};s[K]=M;assert(close(s));dfs(s,B,0,0);
 cout<<a<<" "<<M<<" "<<K<<": seeds "<<seeds<<" relaxed survivors "<<surv;
 if(surv){cout<<" Vbounds "<<minV<<".."<<maxV<<" counts(n,maxb):";
  for(auto [k,v]:dist)cout<<" "<<k.first<<","<<k.second<<"="<<v;
 }
 cout<<endl;
}
'''
start=monotonic()
with TemporaryDirectory() as td:
    path=Path(td)/"test.cpp";exe=Path(td)/"test"
    path.write_text(cpp)
    run([which("g++") or "clang++","-std=c++17","-O3",str(path),"-o",str(exe)],check=True)
    for a,M in [(6,3),(6,4),(7,3),(7,4),(7,5),(8,3),(8,4),(8,5),(8,6)]:
        for k in (7,11,21,51,170):
            rem=258-(monotonic()-start)
            if rem<=1:break
            try:
                r=run([str(exe),str(a),str(M),str(k)],text=True,capture_output=True,timeout=rem,check=True)
                print(r.stdout.strip(),flush=True)
            except TimeoutExpired:
                print("partial",a,M,k,flush=True)
                break
        else:continue
        break
```
