```python
from itertools import combinations
from collections import Counter
import os, shutil, subprocess, tempfile

# Twelve ordinary lines through a doubled color use 24 of the 28 LL
# edges. The remaining four appear as 4 or as 2+2, since each projected
# direction contains an even number of LL edges. With 2+2, start at
# whichever exceptional event is followed by the shorter ordinary gap
# (at most six). With 4, start at that event: four independent swaps or
# a triple reversal and a disjoint swap. No assumption of equal spacings.
#
# For all twelve required parallelisms impose 3D determinant equations
# on the eight light sites. Full rank modulo 101 proves full rank over Q;
# a modular rank deficiency is only counted as unresolved. Retain the
# full marked sweep for each modular survivor for later rational tests.
src=r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <map>
#include <set>
#include <vector>
using namespace std;
using U=uint32_t;
using P=array<int,8>;
constexpr int M=101;
int ei[8][8],ends[28][2],ti[8][8][8],fac[9],invs[M];
int dr[28][28][7][35];
P p;
array<int,12> h;
int special[4],r2,sh,exceptionAt;
vector<U> active[13];
bool can[40320];
long long nodes,leaves;
map<int,long long> ranks;
set<vector<int>> survivors;

int prank(const P& v){
 int s=0,r=0;
 for(int i=0;i<7;i++){
  int x=v[i];r+=(x-__builtin_popcount(s&((1<<x)-1)))*fac[7-i];
  s|=1<<x;
 }
 return r;
}
void makeparts(int k,P &v,int n){
 if(k==8){
  int size[8]={};U m=0;
  for(int i=0;i<8;i++){
   if(++size[v[i]]>6)return;
   for(int j=0;j<i;j++)if(v[i]==v[j])m|=1u<<ei[i][j];
  }
  if(__builtin_popcount(m)>=2)active[0].push_back(m);
  return;
 }
 for(int j=0;j<=n;j++){v[k]=j;makeparts(k+1,v,max(n,j+1));}
}
bool covers(const vector<U>& ids){
 U s[28]={};
 for(U m:ids)for(U t=m;t;t&=t-1)s[__builtin_ctz(t)]|=m;
 for(U t:s)if(t!=(1u<<28)-1)return false;
 return true;
}
void init(){
 fac[0]=1;for(int i=1;i<=8;i++)fac[i]=i*fac[i-1];
 for(int i=1;i<M;i++)for(int j=1;j<M;j++)if(i*j%M==1)invs[i]=j;
 int k=0;
 for(int i=0;i<8;i++)for(int j=i+1;j<8;j++){
  ends[k][0]=i;ends[k][1]=j;ei[i][j]=ei[j][i]=k++;
 }
 k=0;
 for(int i=1;i<8;i++)for(int j=i+1;j<8;j++)for(int l=j+1;l<8;l++)ti[i][j][l]=k++;
 for(int e=0;e<28;e++)for(int f=e+1;f<28;f++)for(int l=1;l<8;l++){
  for(int a=0;a<2;a++)for(int b=0;b<2;b++){
   int i=ends[e][a],j=ends[f][b];
   if(!i||!j||i==j||i==l||j==l)continue;
   array<int,3> t={i,j,l};sort(t.begin(),t.end());
   int sg=((i>j)+(i>l)+(j>l)+a+b)&1;
   dr[e][f][l-1][ti[t[0]][t[1]][t[2]]]+=sg?-1:1;
  }
 }
 P v={7,6,5,4,3,2,1,0};
 can[40319]=true;
 for(int r=40318;r>=0;r--){
  prev_permutation(v.begin(),v.end());
  for(int i=0;i<7&&!can[r];i++)if(v[i]<v[i+1])
   for(int j=i+2;j<7&&!can[r];j++)if(v[j]<v[j+1]){
    swap(v[i],v[i+1]);swap(v[j],v[j+1]);
    can[r]=can[prank(v)];
    swap(v[i],v[i+1]);swap(v[j],v[j+1]);
   }
 }
 v.fill(0);makeparts(1,v,1);
}
int rank3(){
 int basis[35][35]={},rank=0;
 for(int w:h)for(int k=0;k<7;k++){
  int t[35];
  for(int a=0;a<35;a++)t[a]=(dr[w/28][w%28][k][a]+M)%M;
  for(int j=0;j<35;j++)if(t[j]){
   if(!basis[j][j]){
    int inv=invs[t[j]];
    for(int a=j;a<35;a++)basis[j][a]=t[a]*inv%M;
    if(++rank==35)return rank;
    break;
   }
   int b=M-t[j];
   for(int a=j;a<35;a++)t[a]=(t[a]+b*basis[j][a])%M;
  }
 }
 return rank;
}
void dfs(int d,int step){
 ++nodes;
 if(d==12 && (sh==4||step>exceptionAt)){
  ++leaves;int r=rank3();ranks[r]++;
  if(r<35){
   vector<int> key={sh,special[0],special[1],special[2],special[3]};
   if(sh==2 && key[1]*28+key[2]>key[3]*28+key[4]){
    swap(key[1],key[3]);swap(key[2],key[4]);
   }
   if(sh==4)sort(key.begin()+1,key.end());
   key.insert(key.end(),h.begin(),h.end());
   sort(key.begin()+5,key.end());
   survivors.insert(key);
  }
  return;
 }
 bool exc=sh==2 && step==exceptionAt;
 for(int i=0;i<7;i++)if(p[i]<p[i+1])
 for(int j=i+2;j<7;j++)if(p[j]<p[j+1]){
  int e=ei[p[i]][p[i+1]],f=ei[p[j]][p[j+1]];
  if(e>f)swap(e,f);
  swap(p[i],p[i+1]);swap(p[j],p[j+1]);
  if(can[prank(p)]){
   if(exc){
    special[2]=e;special[3]=f;
    dfs(d,step+1);
   }else if(d<12){
    auto &next=active[d+1];
    next.clear();
    for(U m:active[d])if(!(((m>>e)^(m>>f))&1u))next.push_back(m);
    if(d<5||covers(next)){
     h[d]=28*e+f;dfs(d+1,step+1);
    }
   }
  }
  swap(p[i],p[i+1]);swap(p[j],p[j+1]);
 }
}
int main(){
 init();
 for(sh=2;sh<=4;sh+=2){
  for(int gap=0;gap<=(sh==2?6:0);gap++){
   nodes=leaves=0;ranks.clear();exceptionAt=gap+1;
   for(int mask=1;mask<128;mask++){
    int k=0;
    for(int l=0;l<8;){
     int r=l;while(mask&(1<<r))r++;
     for(int i=l;i<=r;i++){
      p[i]=l+r-i;
      for(int j=i+1;j<=r;j++){if(k<4)special[k]=ei[i][j];k++;}
     }
     l=r+1;
    }
    if(k!=sh || !can[prank(p)])continue;
    if(sh==2 && special[0]>special[1])swap(special[0],special[1]);
    dfs(0,1);
   }
   cout<<"case "<<sh<<" gap "<<gap<<" nodes "<<nodes<<" leaves "<<leaves<<" ranks";
   for(auto [r,n]:ranks)cout<<" "<<r<<":"<<n;
   cout<<" distinct unresolved so far "<<survivors.size()<<endl;
  }
 }
 cout<<"distinct unresolved marked patterns: "<<survivors.size()<<"\n";
 int k=0;
 for(auto &key:survivors){
  if(k++>=12)break;
  cout<<"exception type "<<key[0]<<" edges";
  for(int j=1;j<=4;j++)cout<<" "<<key[j];
  cout<<" required pairs";
  for(int j=5;j<17;j++)cout<<" "<<key[j]/28<<","<<key[j]%28;
  cout<<"\n";
 }
}
'''
cc=shutil.which("g++") or shutil.which("clang++")
assert cc
with tempfile.TemporaryDirectory() as td:
    path=os.path.join(td,"twelve.cpp")
    with open(path,"w") as f:f.write(src)
    exe=os.path.join(td,"twelve")
    subprocess.run([cc,"-std=c++17","-O3",path,"-o",exe],check=True)
    subprocess.run([exe],check=True)
```
