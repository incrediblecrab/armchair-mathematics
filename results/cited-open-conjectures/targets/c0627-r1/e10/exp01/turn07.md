```python
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess, shutil

# For a putative avoiding U of total XOR y, every subset L of every
# partial choice must fail BOTH as K=L and as K=U\L. Track all such
# XORs incrementally, instead of waiting until U is complete.
src = r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdio>
#include <cstdint>
#include <vector>
using namespace std;
using W=uint64_t; using I=uint32_t;
const I ALL=(1u<<25)-1;
int pc(I x){return __builtin_popcount(x);}
int bit(I x){return __builtin_ctz(x);}
const int A[]={0,6,5,3,7};
int g[25],T[72][25],decod[32768];
W en[25],sm[]={0x5555555555555555ULL,0x3333333333333333ULL,
 0x0f0f0f0f0f0f0f0fULL,0x00ff00ff00ff00ffULL,
 0x0000ffff0000ffffULL,0x00000000ffffffffULL};
W sx(W x,int b){
 while(b){int j=bit(b);b&=b-1;int s=1<<j;W m=sm[j];x=((x&m)<<s)|((x>>s)&m);}return x;
}
struct Pkt{I mask;int w,s,c;};
using Layers=array<W,17>;
struct Search{
 int t,v,y,nodes=0,limit;I V,fail=0;bool limited=false;
 Layers ban; I adj[25];
 bool dfs(I left,I picked,int size,int x,const Layers &r){
  int need=t-size;
  if(!need){if(x!=y)return false;fail=picked;return true;}
  if(pc(left)<need || pc((left|picked)&V)<t-(19-v))return false;
  if(++nodes>limit){limited=true;return true;}
  while(pc(left)>=need){
   int i=bit(left);I m=1u<<i;left-=m;
   if(pc((picked|m)&~V)>19-v)continue;
   if(need==1 && (x^g[i])!=y)continue;
   I nl=left&adj[i];if(pc(nl)<need-1)continue;
   Layers q;bool hit=false;q[0]=1;
   for(int k=1;k<=size+1;k++){
    W add=sx(r[k-1],g[i]);if(add&ban[k]){hit=true;break;}
    q[k]=add|(k<=size?r[k]:0);
   }
   if(!hit && dfs(nl,picked|m,size+1,x^g[i],q))return true;
  }
  return false;
 }
 bool obstruction(const Layers &opt){
  Layers r{};r[0]=1;
  for(y=0;y<64;y++){
   for(int k=0;k<=t;k++)ban[k]=opt[k]|sx(opt[t-k],y);
   if(ban[0]&1)continue;
   I L=0;for(int i=0;i<25;i++)if(!(ban[1]>>g[i]&1))L|=1u<<i;
   if(pc(L)<t||pc(L&V)<t-(19-v))continue;
   for(I a=L;a;a&=a-1){int i=bit(a);adj[i]=0;
    for(I b=L;b;b&=b-1){int j=bit(b);
     if(!(ban[2]>>(g[i]^g[j])&1))adj[i]|=1u<<j;
    }
   }
   if(dfs(L,0,0,0,r))return true;
  }
  return false;
 }
};
int main(){
 int a[]={0,1,2,3,4},gi=0;
 do{int b[]={0,1,2,3,4};do{for(int tr:{0,1}){
  for(int i=0;i<25;i++)T[gi][i]=tr?5*b[i%5]+a[i/5]:5*a[i/5]+b[i%5];gi++;
 }}while(next_permutation(b+1,b+4));}while(next_permutation(a+1,a+4));
 for(int i=0;i<25;i++){g[i]=A[i/5]+8*A[i%5];
  for(int j=0;j<6;j++)if(g[i]>>j&1)en[i]|=1ull<<(5*j);}
 for(int i=0;i<32768;i++)for(int j=0;j<3;j++)for(int h=0;h<3;h++)
  decod[i]|=((i>>(5*j+h))&1)<<(6*h+j);
 for(int t:{8,9,10}){
  auto start=chrono::steady_clock::now();
  int v=33-2*t,holes=25-v;vector<unsigned char> seen(1u<<25);
  long long vv=0,closed=0,pairs=0,full=0,pruned=0,miss=0,lim=0,reps=0,nodes=0;
  bool complete=true,ex=false;
  for(I H=(1u<<holes)-1;H<=ALL;){
   I V=ALL^H,low=H&-H,nxt=H+low;H=nxt|(((nxt^H)/low)>>2);
   if(seen[V])continue;
   if(!(reps%128) && chrono::duration<double>(chrono::steady_clock::now()-start).count()>(t==8?70:t==9?94:112)){
    complete=false;break;
   }
   int mult=0;for(int j=0;j<72;j++){I m=0;
    for(I z=ALL^V;z;z&=z-1)m|=1u<<T[j][bit(z)];
    m^=ALL;if(!seen[m]){seen[m]=1;mult++;}
   }
   vv+=mult;reps++;
   int pos[20],n=0;for(I z=V;z;z&=z-1)pos[n++]=bit(z);
   int l=v/2,r=v-l;W Z[2][512]={};
   for(int a=0;a<2;a++)for(int i=1;i<(1<<(a?r:l));i++)
    Z[a][i]=Z[a][i&(i-1)]+en[pos[(a?l:0)+bit(i)]];
   W F[20][64]={};vector<Pkt>P;
   for(int i=0;i<(1<<r);i++)for(int j=0;j<(1<<l);j++){
    W z=Z[1][i]+Z[0][j];
    int sig=decod[z&32767]|(decod[(z>>15)&32767]<<3);
    int w=pc(i)+pc(j),u=sig&63,s=(sig>>6)&63;
    F[w][u]|=1ull<<s;
    if(!u && !(w&1))P.push_back({I((i<<l)|j),w,s,(sig>>12)&63});
   }
   Layers opts[20]{};bool done[20]={};int remain=v;
   for(auto p:P){
    W add[17]={};for(int k=0;k<=t;k++){
     int f=(48-p.w-4*k)/2;
     if(f>=0&&f<=v)add[k]=sx(F[f][p.s],p.c^p.s);
    }
    for(I ds=((1u<<v)-1)^p.mask;ds;ds&=ds-1){
     int d=bit(ds);if(done[d])continue;
     for(int k=0;k<=t;k++){
      opts[d][k]|=add[k];
      if(opts[d][k]==~W(0) || (!k&&(opts[d][0]&1))){
       done[d]=true;remain--;break;
      }
     }
    }
    if(!remain)break;
   }
   bool all=true;int status[20]={};
   for(int d=0;d<v;d++){
    pairs+=mult;
    if(done[d]){full+=mult;continue;}
    int j=0;while(j<d && (done[j]||opts[j]!=opts[d]))j++;
    if(j<d)status[d]=status[j];
    else{
     Search s{};s.t=t;s.v=v;s.V=V;s.limit=100000;
     bool bad=s.obstruction(opts[d]);nodes+=s.nodes;
     status[d]=!bad?1:s.limited?2:3;
     if(bad&&!ex){
      printf("first uncleared t=%d V=%u d=%d U=%u limited=%d\n",t,V,pos[d],s.fail,s.limited);ex=true;
     }
    }
    if(status[d]==1)pruned+=mult;
    else {all=false;if(status[d]==2)lim+=mult;else miss+=mult;}
   }
   if(all)closed+=mult;
  }
  printf("t=%d complete=%d reps=%lld labeled_V=%lld fully_closed_V=%lld "
   "V,d=%lld full_layer=%lld subset_search_closed=%lld restricted_miss=%lld limited=%lld nodes=%lld\n",
   t,complete,reps,vv,closed,pairs,full,pruned,miss,lim,nodes);fflush(stdout);
 }
}
'''
with TemporaryDirectory() as d:
    p=Path(d)/'both.cpp'; e=Path(d)/'both'
    p.write_text(src)
    subprocess.run([shutil.which("g++") or "clang++","-O3","-march=native","-std=c++17",str(p),"-o",str(e)],check=True)
    subprocess.run([str(e)],check=True)
```
