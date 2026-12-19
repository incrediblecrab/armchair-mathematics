```python
from itertools import combinations
from functools import lru_cache
import os, shutil, subprocess, tempfile

# A pencil with >=13 ordinary lines leaves only two of the 28 light-light
# edges unaccounted for. In EACH quotient direction the number of LL edges
# is even: the total number of non-d spatial edges in its plane is
# LL+2*LH+4*HH and is even. Thus the eight projected lights have exactly
# 14 directions of two edges each, with no collinear triple. Thirteen
# double events must lift as genuine spatial parallelisms. Start the
# quotient half-turn just before the one unrequired event; labels then
# start in identity order without loss. This also covers 14 ordinary lines.
#
# For ANY two light edges e,f there is a normal annihilating both. Its
# equality partition of the eight lights must put both edges inside blocks,
# and every required parallelism must have BOTH edges internal or NEITHER.
# No block can exceed six lights (the cap from turn 3). Also count any use
# of this cap separately by comparing to the weaker seven-light cap.
# Enforce this global forced-plane condition while enumerating complete
# paired-swap sequences, not as 14 separate local pencil profiles.

@lru_cache(None)
def total(p):
    moves = [i for i in range(7) if p[i]<p[i+1]]
    if not moves:
        return 1
    ans=0
    for i,j in combinations(moves,2):
        if j==i+1:
            continue
        q=list(p)
        q[i],q[i+1]=q[i+1],q[i]
        q[j],q[j+1]=q[j+1],q[j]
        ans+=total(tuple(q))
    return ans
print("Raw complete sweeps with the unrequired event first:",
      total(tuple(range(8))),flush=True)

src=r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <set>
#include <vector>
using namespace std;
using U=uint32_t;
using V=array<int,8>;
constexpr U ALL=(1u<<28)-1;
int ei[8][8],a[28],b[28],cap;
vector<U> partitions;
vector<int> active[15];
V p;
array<int,14> hist;
long long visits[15],dead[15],leaves;
vector<array<int,14>> examples;
set<array<int,14>> patterns;
bool cutoff;
chrono::steady_clock::time_point deadline;

void parts(int k,V &v,int n){
 if(k==8){
  int size[8]={};
  U mask=0;
  for(int i=0;i<8;i++){
   if(++size[v[i]]>cap)return;
   for(int j=0;j<i;j++)if(v[i]==v[j])mask|=1u<<ei[i][j];
  }
  if(__builtin_popcount(mask)>=2)partitions.push_back(mask);
  return;
 }
 for(int j=0;j<=n;j++){v[k]=j;parts(k+1,v,max(n,j+1));}
}
// A union of masks is NOT enough: each edge must co-occur with EACH
// other edge in some single partition. Accumulate one union per edge.
bool paircover(const vector<int> &ids){
 U seen[28]={};
 for(int h:ids){
  U m=partitions[h];
  for(U t=m;t;t&=t-1)seen[__builtin_ctz(t)]|=m;
 }
 for(U m:seen)if(m!=ALL)return false;
 return true;
}
void dfs(int d){
 visits[d]++;
 if(!(visits[d]&32767) && chrono::steady_clock::now()>deadline){
  cutoff=true;return;
 }
 if(d==14){
  leaves++;
  auto key=hist;
  sort(key.begin()+1,key.end());
  if(patterns.size()<100000)patterns.insert(key);
  if(examples.size()<3)examples.push_back(hist);
  return;
 }
 for(int i=0;i<7;i++)if(p[i]<p[i+1])
 for(int j=i+2;j<7;j++)if(p[j]<p[j+1]){
  int e=ei[p[i]][p[i+1]], f=ei[p[j]][p[j+1]];
  hist[d]=min(e,f)*28+max(e,f);
  auto &next=active[d+1];
  next.clear();
  if(d==0)next=active[0]; // the exceptional event need not lift
  else{
   U E=1u<<e,F=1u<<f;
   for(int h:active[d]){
    U m=partitions[h];
    if(bool(m&E)==bool(m&F))next.push_back(h);
   }
   if(d>=5 && !paircover(next)){dead[d+1]++;continue;}
  }
  swap(p[i],p[i+1]);swap(p[j],p[j+1]);
  dfs(d+1);
  swap(p[i],p[i+1]);swap(p[j],p[j+1]);
  if(cutoff)return;
 }
}
int main(){
 int k=0;
 for(int i=0;i<8;i++)for(int j=i+1;j<8;j++){
  a[k]=i;b[k]=j;ei[i][j]=ei[j][i]=k++;
 }
 while(cin>>cap){
  partitions.clear();patterns.clear();examples.clear();
  for(auto &v:active)v.clear();
  fill(visits,visits+15,0);fill(dead,dead+15,0);leaves=0;cutoff=false;
  V v{};parts(1,v,1);
  for(int h=0;h<(int)partitions.size();h++)active[0].push_back(h);
  for(int i=0;i<8;i++)p[i]=i;
  deadline=chrono::steady_clock::now()+chrono::seconds(112);
  dfs(0);
  cout<<"cap "<<cap<<" usable partitions "<<partitions.size()
      <<" exhaustive "<<!cutoff<<" surviving full sweeps "<<leaves
      <<" distinct labeled marked patterns (capped at 100000) "<<patterns.size()<<"\n";
  cout<<"visited by depth";
  for(auto x:visits)cout<<" "<<x;
  cout<<"\npair-cover exclusions by depth";
  for(auto x:dead)cout<<" "<<x;
  cout<<"\n";
  for(auto &s:examples){
   cout<<"example (exception first)";
   for(int w:s)cout<<" "<<w/28<<","<<w%28;
   cout<<"\n";
  }
  cout<<flush;
 }
}
'''
cc=shutil.which("g++") or shutil.which("clang++")
assert cc
with tempfile.TemporaryDirectory() as td:
    path=os.path.join(td,"lights.cpp")
    with open(path,"w") as f:f.write(src)
    exe=os.path.join(td,"lights")
    subprocess.run([cc,"-std=c++17","-O3",path,"-o",exe],check=True)
    subprocess.run([exe],input=b"6\n7\n",check=True)
```
