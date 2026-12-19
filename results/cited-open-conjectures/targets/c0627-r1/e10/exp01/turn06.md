```python
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess, shutil

# All assignments with the same U={B>=2} dominate 5*1_U on U
# before the loss. One exact margin computation therefore tests an
# entire family, without enumerating V, S, or individual twists.
src = r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdio>
#include <cstdint>
#include <vector>
using namespace std;
using I=uint32_t;
using W=uint64_t;
const I ALL=(1u<<25)-1;
int pc(I x){return __builtin_popcount(x);}
int bit(I x){return __builtin_ctz(x);}
int T[72][25];
struct Margin{array<int,5> a; array<unsigned char,32> sub;};
vector<Margin> margins;
void gen(int i,int rem,int t,Margin m){
 if(i==5){
  if(rem)return;
  m.sub[0]=0;
  for(int j=1;j<32;j++)m.sub[j]=m.sub[j&(j-1)]+m.a[bit(j)];
  margins.push_back(m);return;
 }
 int v[]={-1,1,1,1,-2};
 for(int h=(t*v[i])&7;h<=min(35,rem);h+=8){
  m.a[i]=h;gen(i+1,rem-h,t,m);
 }
}
struct Result{bool feasible;I live;int used;};
Result test(const array<int,25>&H,I live){
 int row[5]={},col[5]={},h[5][32]={},total=0;
 for(int i=0;i<5;i++){
  for(int j=0;j<5;j++){row[i]+=H[5*i+j];col[j]+=H[5*i+j];}
  total+=row[i];
  for(int j=1;j<32;j++)h[i][j]=h[i][j&(j-1)]+H[5*i+bit(j)];
 }
 vector<pair<int,int>> R,C;
 for(int id=0;id<(int)margins.size();id++){
  const auto &m=margins[id];int rs=0,cs=0;bool r=true,c=true;
  for(int j=0;j<5;j++){
   r&=m.a[j]<=row[j];c&=m.a[j]<=col[j];
   rs+=abs(total*m.a[j]-48*row[j]);
   cs+=abs(total*m.a[j]-48*col[j]);
  }
  if(r)R.emplace_back(rs,id);
  if(c)C.emplace_back(cs,id);
 }
 if(R.empty()||C.empty())return {false,live,0};
 sort(R.begin(),R.end());sort(C.begin(),C.end());
 bool any=false;int used=0;
 for(auto rr:R){
  const auto&r=margins[rr.second];int bound[32]={};I kill[32]={};
  for(int j=1;j<32;j++)for(int i=0;i<5;i++){
   bound[j]+=min(h[i][j],r.a[i]);
   if(h[i][j]<=r.a[i])kill[j]|=I(j)<<(5*i);
  }
  for(auto cc:C){
   const auto&c=margins[cc.second];I k=0;bool feasible=true;
   for(int j=1;j<32;j++){
    if(c.sub[j]>bound[j]){feasible=false;break;}
    if(c.sub[j]==bound[j])k|=kill[j];
   }
   if(!feasible)continue;
   any=true;if((live&~k)!=0)used++;
   live&=k;
   if(!live)return {true,0,used};
  }
 }
 return {any,live,used};
}
int main(){
 int a[]={0,1,2,3,4},z=0;
 do{int b[]={0,1,2,3,4};do{for(int tr:{0,1}){
  for(int i=0;i<25;i++)T[z][i]=tr?5*b[i%5]+a[i/5]:5*a[i/5]+b[i%5];
  z++;
 }}while(next_permutation(b+1,b+4));}while(next_permutation(a+1,a+4));
 for(int u=0;u<8;u++)gen(0,48,u,Margin{});
 for(int t:{16,15,14,13,12,11,10}){
  int v=33-2*t;
  vector<unsigned char> seen(1u<<25);
  W count=0,robust=0,fragile=0,absent=0,badloss=0,pairs[20]={};
  W extClosed=0,extOpen=0,extDeferred=0;int ex=0,maxUsed=0;
  auto start=chrono::steady_clock::now();bool complete=true;
  for(I U=(1u<<t)-1;U<=ALL;){
   I orig=U,l=U&-U,nxt=U+l;U=nxt|(((nxt^U)/l)>>2);
   if(seen[orig])continue;
   int mult=0;for(int z=0;z<72;z++){
    I m=0;for(I s=orig;s;s&=s-1)m|=1u<<T[z][bit(s)];
    if(!seen[m]){seen[m]=1;mult++;}
   }
   count+=mult;
   array<int,25> H{};for(I s=orig;s;s&=s-1)H[bit(s)]=5;
   Result r=test(H,orig);
   if(!r.live){robust+=mult;maxUsed=max(maxUsed,r.used);continue;}
   if(r.feasible)fragile+=mult;else absent+=mult;
   badloss+=mult*pc(r.live);pairs[pc(r.live)]+=mult;
   if(!ex){printf("first U t=%d mask=%u feasible=%d live=%u\n",t,orig,r.feasible,r.live);ex=1;}
   // For t>=13 try all possible *single* mandatory V bonuses, reusing
   // the already certified loss locations. If all allowed V must
   // contain a good singleton, all assignments over this U are closed.
   // Cap this additional computation; deferred means not tested.
   if(t>=13 && chrono::duration<double>(chrono::steady_clock::now()-start).count()<12){
    I bad=0;
    for(int i=0;i<25;i++){
     I m=1u<<i;H[i]+=(orig&m)?2:3;
     I live=r.live|((!r.feasible)?m:0);
     if(test(H,live).live)bad|=m;
     H[i]-=(orig&m)?2:3;
    }
    if(pc(bad&orig)+min(pc(bad&~orig),19-t)<v)extClosed+=mult;
    else extOpen+=mult;
   }else extDeferred+=mult;
   if(chrono::duration<double>(chrono::steady_clock::now()-start).count()>32){
    complete=false;break;
   }
  }
  printf("t=%d complete=%d U=%llu robust=%llu fragile=%llu absent=%llu "
   "failed_internal_losses=%llu max_helpful_pairs=%d extra_singleton_closed=%llu "
   "singletons_insufficient=%llu singletons_deferred=%llu\n",t,complete,
   (unsigned long long)count,(unsigned long long)robust,(unsigned long long)fragile,
   (unsigned long long)absent,(unsigned long long)badloss,maxUsed,(unsigned long long)extClosed,
   (unsigned long long)extOpen,(unsigned long long)extDeferred);fflush(stdout);
 }
}
'''
with TemporaryDirectory() as d:
    p=Path(d)/'core.cpp'; e=Path(d)/'core'
    p.write_text(src)
    subprocess.run([shutil.which("g++") or "clang++","-O3","-march=native","-std=c++17",str(p),"-o",str(e)],check=True)
    subprocess.run([str(e)],check=True)
```
