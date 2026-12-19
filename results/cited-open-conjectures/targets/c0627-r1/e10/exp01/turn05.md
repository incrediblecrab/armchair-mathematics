```python
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess, shutil

# For fixed V and loss d, P <= V\{d}, F <= V, K <= U are independent:
# Y=P+2F+4K fits H-e_d even when the three subsets overlap.
# Compute the entire acceptable (|K|, XOR K) table before choosing U.
src=r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdio>
#include <cstdint>
#include <vector>
using namespace std;
using W=uint64_t;
using I=uint32_t;
int pc(I x){return __builtin_popcount(x);}
int bit(I x){return __builtin_ctz(x);}
const I ALL=(1u<<25)-1;
const int A[]={0,6,5,3,7};
int g[25],T[72][25],decode[32768];
W en[25],swapmask[]={0x5555555555555555ULL,0x3333333333333333ULL,
 0x0f0f0f0f0f0f0f0fULL,0x00ff00ff00ff00ffULL,
 0x0000ffff0000ffffULL,0x00000000ffffffffULL};
W shiftxor(W x,int b){
 while(b){int j=bit(b);b&=b-1;int s=1<<j;W m=swapmask[j];
 x=((x&m)<<s)|((x>>s)&m);}return x;
}
struct Pkt{I mask;int p,s,b;};
struct Search{
 W *ok;int t,v,y,nodes;I V,fail=0;bool limited=false;
 I adj[25];
 bool dfs(I left,I picked,int size,int x){
  if(++nodes>16000){limited=true;return true;}
  int need=t-size;
  if(!need){
   if(x!=y)return false;
   int G[16],n=0;for(I a=picked;a;a&=a-1)G[n++]=g[bit(a)];
   int z=0,k=0;
   for(int i=0;i<(1<<t);i++){
    if(i){int j=bit(i);z^=G[j];k+=((i^(i>>1))>>j&1)?1:-1;}
    if(ok[k]>>z&1)return false;
   }
   fail=picked;return true;
  }
  if(pc(left)<need || pc((left|picked)&V)<t-(19-v))return false;
  while(pc(left)>=need){
   int i=bit(left);left&=left-1;
   if(pc((picked|(1u<<i))&~V)>19-v)continue;
   if(dfs(left&adj[i],picked|(1u<<i),size+1,x^g[i]))return true;
  }
  return false;
 }
 // If an avoiding U has XOR y, every one- or two-point omission
 // must miss the corresponding acceptable layer.
 bool obstruction(){
  for(y=0;y<64;y++){
   if(ok[t]>>y&1)continue;
   I L=0;for(int i=0;i<25;i++)if(!(ok[t-1]>>(y^g[i])&1))L|=1u<<i;
   if(pc(L)<t||pc(L&V)<t-(19-v))continue;
   for(I a=L;a;a&=a-1){int i=bit(a);adj[i]=0;
    for(I b=L;b;b&=b-1){int j=bit(b);
     if(!(ok[t-2]>>(y^g[i]^g[j])&1))adj[i]|=1u<<j;
    }
   }
   if(dfs(L,0,0,0))return true;
  }return false;
 }
};
int main(){
 int a[]={0,1,2,3,4},gi=0;
 do{int b[]={0,1,2,3,4};do{for(int tr=0;tr<2;tr++,gi++)
  for(int i=0;i<25;i++)T[gi][i]=tr?5*b[i%5]+a[i/5]:5*a[i/5]+b[i%5];
 }while(next_permutation(b+1,b+4));}while(next_permutation(a+1,a+4));
 for(int i=0;i<25;i++){g[i]=A[i/5]+8*A[i%5];
  for(int j=0;j<6;j++)if(g[i]>>j&1)en[i]|=1ull<<(5*j);}
 // Bits 0..2, 6..8 and 12..14 encode successive coordinate bit planes.
 for(int i=0;i<32768;i++)for(int j=0;j<3;j++)for(int h=0;h<3;h++)
  decode[i]|=((i>>(5*j+h))&1)<<(6*h+j);
 for(int t: {8,9,10}){
  auto start=chrono::steady_clock::now();
  int v=33-2*t,holes=25-v; vector<unsigned char> seen(1u<<25);
  long long vv=0,closed=0,pairs=0,full=0,clique=0,miss=0,lim=0,reps=0;
  bool complete=true,ex=false;
  for(I H=(1u<<holes)-1;H<=ALL;){
   I V=ALL^H,low=H&-H,nxt=H+low;H=nxt|(((nxt^(nxt-low))/low)>>2);
   if(seen[V])continue;
   if(!(reps%256) && chrono::duration<double>(chrono::steady_clock::now()-start).count()>70){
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
    int sig=decode[z&32767]|(decode[(z>>15)&32767]<<3);
    int w=pc(i)+pc(j),u=sig&63,s=(sig>>6)&63;
    F[w][u]|=1ull<<s;
    if(!u && !(w&1))P.push_back({I((i<<l)|j),w,s,(sig>>12)&63});
   }
   // Add each P's F contributions once, for all loss cells not used in P.
   W opts[20][17]={};bool done[20]={};int remain=v;
   for(auto p:P){
    W add[17]={};for(int k=0;k<=t;k++){
     int f=(48-p.p-4*k)/2;
     if(f>=0&&f<=v)add[k]=shiftxor(F[f][p.s],p.b^p.s);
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
   bool all=true;
   for(int d=0;d<v;d++){
    pairs+=mult;
    if(done[d]){full+=mult;continue;}
    Search s{};s.ok=opts[d];s.t=t;s.v=v;s.V=V;
    if(!s.obstruction()){clique+=mult;continue;}
    all=false;
    if(s.limited)lim+=mult;else miss+=mult;
    if(!ex&&!s.limited){printf("restricted miss t=%d V=%u d=%d U=%u\n",t,V,pos[d],s.fail);ex=true;}
   }
   if(all)closed+=mult;
  }
  printf("t=%d complete=%d reps=%lld labeled_V=%lld fully_closed_V=%lld "
   "V,d=%lld full_XOR_layer=%lld omission_search_closed=%lld restricted_miss=%lld node_limit=%lld\n",
   t,complete,reps,vv,closed,pairs,full,clique,miss,lim);fflush(stdout);
 }
}
'''
with TemporaryDirectory() as d:
    p=Path(d)/'carry.cpp'; e=Path(d)/'carry'
    p.write_text(src)
    subprocess.run([shutil.which("g++") or "clang++","-O3","-march=native","-std=c++17",str(p),"-o",str(e)],check=True)
    subprocess.run([str(e)],check=True)
```
