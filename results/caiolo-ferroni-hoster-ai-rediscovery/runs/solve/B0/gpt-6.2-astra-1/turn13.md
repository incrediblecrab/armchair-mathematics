```python
import subprocess, tempfile, shutil
from pathlib import Path
src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <set>
#include <unordered_set>
#include <vector>
using namespace std;
using mask=uint32_t;
using col=array<uint64_t,32>;
const mask ALL=0xfffffffeU;
mask hyp[32];
int pop(mask v){return __builtin_popcount(v);}
int rk(mask v){
 int basis[5]={},r=0;
 while(v){
  int i=__builtin_ctz(v);v&=v-1;
  for(int j=4;j>=0;--j)if(i>>j&1){
   if(basis[j])i^=basis[j];else{basis[j]=i;++r;break;}
  }
 }
 return r;
}
col colors(mask s){
 col c{};for(int a=1;a<32;a++){
  auto e=uint64_t(1)<<(4*pop(hyp[a]&s));
  for(mask v=hyp[a];v;v&=v-1)c[__builtin_ctz(v)]+=e;
 }
 for(int i=1;i<32;i++)c[i]=2*c[i]+((s>>i)&1);
 return c;
}
struct iso {
 const col &a,&b;
 int bs[5],ord[32],sp[32]={},im[32]={};
 vector<int> targets[5];
 bool rec(int k,mask used){
  if(k==5)return true;
  int n=1<<k;
  for(int v:targets[k]){
   if(used&(1U<<v))continue;
   mask t=used;
   for(int i=0;i<n;i++){
    int x=im[i]^v;
    if(b[x]!=a[sp[n+i]])goto fail;
    im[n+i]=x;t|=1U<<x;
   }
   if(rec(k+1,t))return true;
   fail:;
  }
  return false;
 }
 bool run(){
  int n=1;mask seen=1;
  for(int k=0;k<5;k++){
   int u=0,best=33;
   for(int j=1;j<32;j++)if(!(seen>>j&1)){
    int cnt=count(b.begin()+1,b.end(),a[j]);
    if(cnt<best)best=cnt,u=j;
   }
   if(!best)return false;
   for(int j=1;j<32;j++)if(a[u]==b[j])targets[k].push_back(j);
   for(int i=0;i<n;i++){int x=sp[i]^u;sp[n+i]=x;seen|=1U<<x;}
   n*=2;
  }
  return rec(0,1);
 }
};
int main(){
 for(int a=1;a<32;a++)for(int i=1;i<32;i++)if(!(pop(a&i)&1))hyp[a]|=1U<<i;
 vector<mask> level{0},reps{0};
 for(int k=1;k<=15;k++){
  vector<mask> next;
  map<col,vector<col>> tab;
  unordered_set<mask> tried;
  for(auto u:level)for(int j=1;j<32;j++)if(!(u>>j&1)){
   mask s=u|(1U<<j);
   if(!tried.insert(s).second)continue;
   col c=colors(s),key=c;sort(key.begin(),key.end());
   auto& bucket=tab[key];bool found=false;
   for(auto& d:bucket){iso test{c,d};if(test.run()){found=true;break;}}
   if(!found){bucket.push_back(c);next.push_back(s);}
  }
  reps.insert(reps.end(),next.begin(),next.end());level=next;
  cout<<"level "<<k<<" "<<next.size()<<endl;
 }
 set<mask> spaces{0};
 for(int d=0;d<5;d++){
  vector<mask> cur(spaces.begin(),spaces.end());
  for(auto s:cur)if(rk(s)==d)for(int j=1;j<32;j++)if(!(s>>j&1)){
   mask t=s|(1U<<j);
   for(mask v=s;v;v&=v-1)t|=1U<<(__builtin_ctz(v)^j);
   spaces.insert(t);
  }
 }
 assert(spaces.size()==374);
 long long best=1LL<<60;int cnt=0,attain=0;set<array<long long,3>> polys;
 for(mask v:reps)for(mask s:{v,ALL^v})if(rk(s)==5){
  set<mask> fs;for(mask sp:spaces)fs.insert(sp&s);
  vector<mask> fl(fs.begin(),fs.end());int m=fl.size();
  vector<int> r(m);
  vector<array<long long,6>> F(m);
  array<long long,6> h{};
  for(int j=0;j<m;j++){
   r[j]=rk(fl[j]);if(!r[j]){F[j][0]=1;continue;}
   h.fill(0);
   for(int i=0;i<j;i++)if((fl[i]&fl[j])==fl[i]){
    int d=r[j]-r[i],sgn=d%2?1:-1;assert(d>0);
    for(int k=0;k<=r[i];k++){
     long long a=F[i][k]*sgn;
     for(int l=k;l<k+d;l++){h[l]+=a;F[j][l]+=a;}
     F[j][k+d]+=a;
    }
   }
  }
  long long a=h[0],b=h[1]-4*a,c=h[2]-2*h[1]+2*a;
  assert(h[0]==h[4]&&h[1]==h[3]&&a>0&&b>0&&c>0);
  long long D=b*b-4*a*c;
  if(D<0){cout<<"COUNTEREXAMPLE mask "<<s<<" gamma "<<a<<" "<<b<<" "<<c<<endl;return 0;}
  if(D<best){best=D;attain=0;}if(D==best)++attain;
  cnt++;polys.insert({a,b,c});
 }
 cout<<"simple binary rank 5: "<<cnt<<"; distinct gamma: "<<polys.size()<<"; min D: "<<best<<"; #min: "<<attain<<endl;
}
'''
cc=shutil.which('g++') or shutil.which('clang++')
if cc:
 with tempfile.TemporaryDirectory() as d:
  p=Path(d)/'search.cc';p.write_text(src)
  exe=Path(d)/'search'
  subprocess.run([cc,'-std=c++17','-O2',str(p),'-o',str(exe)],check=True)
  subprocess.run([str(exe)],check=True,timeout=275)
else:
 print('no C++ compiler')
```
