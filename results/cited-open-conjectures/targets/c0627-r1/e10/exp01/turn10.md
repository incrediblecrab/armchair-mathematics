```python
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess, shutil

# Exact index of all ten-cell heavy sets. Group by affine hull, then total
# XOR. An index node is certified if one acceptable layer intersects its
# common targets, or if it misses fewer targets than every member attains.
src=r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdio>
#include <cstdint>
#include <unordered_map>
#include <vector>
using namespace std;
using W=uint64_t;using I=uint32_t;
int pc(I x){return __builtin_popcount(x);}
int pop(W x){return __builtin_popcountll(x);}
int bit(I x){return __builtin_ctz(x);}
const I ALL=(1u<<25)-1;
int g[25],T[72][25],decod[32768];
W en[25],sm[]={0x5555555555555555ULL,0x3333333333333333ULL,
 0x0f0f0f0f0f0f0f0fULL,0x00ff00ff00ff00ffULL,
 0x0000ffff0000ffffULL,0x00000000ffffffffULL};
W sx(W x,int b){
 while(b){int j=bit(b);b&=b-1;int s=1<<j;W m=sm[j];x=((x&m)<<s)|((x>>s)&m);}return x;
}
using Layers=array<W,11>;
struct Item{array<W,4> a;I mask;};
struct Node{
 Layers common,uni{};array<int,11> least;I mandatory=ALL;
 Node(){common.fill(~W(0));least.fill(65);}
 void add(const Layers &q,I m){
  mandatory&=m;
  for(int k=1;k<=10;k++){common[k]&=q[k];uni[k]|=q[k];least[k]=min(least[k],pop(q[k]));}
 }
 void absorb(const Node& n){
  mandatory&=n.mandatory;
  for(int k=1;k<=10;k++){common[k]&=n.common[k];uni[k]|=n.uni[k];least[k]=min(least[k],n.least[k]);}
 }
};
struct Bucket{int y;vector<Item> a;vector<Node> chunks;Node summary;};
struct Hull{int ids[64];Node summary;Hull(){fill(ids,ids+64,-1);}};
vector<Bucket> B;vector<Hull> H;unordered_map<W,int> hullid;
void build(int start,int n,I m,int x,int first,W span,const Layers&r){
 if(n==10){
  W aff=sx(span,first);
  auto [it,ins]=hullid.emplace(aff,H.size());if(ins)H.emplace_back();
  auto &h=H[it->second];int &bi=h.ids[x];
  if(bi<0){bi=B.size();B.emplace_back();B.back().y=x;}
  auto &b=B[bi];
  if(b.a.size()%64==0)b.chunks.emplace_back();
  b.a.push_back({{r[2],r[3],r[4],r[5]},m});
  Layers q=r;for(int k=6;k<=10;k++)q[k]=sx(r[10-k],x);
  b.chunks.back().add(q,m);return;
 }
 for(int i=start;i<=25-(10-n);i++){
  Layers q{};q[0]=1;
  for(int k=1;k<=min(5,n+1);k++)q[k]=r[k]|sx(r[k-1],g[i]);
  int f=n?first:g[i];W ns=span==~W(0)?span:(span|sx(span,g[i]^f));
  build(i+1,n+1,m|(1u<<i),x^g[i],f,ns,q);
 }
}
int order[]={5,6,4,7,3,8,2,9,10,1};
bool covered(const Node& n,const Layers& o,I V){
 for(int k:order)if(o[k]&n.common[k])return true;
 for(int k:order)if(pop(n.uni[k]&~o[k])<n.least[k])return true;
 return pc(n.mandatory&~V)>6;
}
W visits=0,scans=0;
I findmiss(const Layers &o,I V){
 if(o[0]&1)return 0;
 struct Ban{array<W,6>x;I one;};Ban bans[64];bool init[64]={};
 for(auto &h:H){
  if(covered(h.summary,o,V))continue;
  for(int bi:h.ids){if(bi<0)continue;auto &b=B[bi];visits++;
   if(covered(b.summary,o,V))continue;
   int y=b.y;auto &ban=bans[y];if(!init[y]){
    init[y]=true;ban.one=0;
    for(int k=0;k<=5;k++)ban.x[k]=o[k]|sx(o[10-k],y);
    for(int i=0;i<25;i++)if(ban.x[1]>>g[i]&1)ban.one|=1u<<i;
   }
   for(int j=0;j<(int)b.chunks.size();j++){
    if(covered(b.chunks[j],o,V))continue;
    int end=min<int>(64*j+64,b.a.size());
    for(int i=64*j;i<end;i++){auto &a=b.a[i];scans++;
     if(a.mask&ban.one || pc(a.mask&~V)>6)continue;
     if(!((a.a[0]&ban.x[2])|(a.a[1]&ban.x[3])|(a.a[2]&ban.x[4])|(a.a[3]&ban.x[5])))return a.mask;
    }
   }
  }
 }
 return 0;
}
struct Pkt{I mask;int w,s,c;};
int main(){
 int A[]={0,6,5,3,7},a[]={0,1,2,3,4},gi=0;
 do{int b[]={0,1,2,3,4};do{for(int tr:{0,1}){
  for(int i=0;i<25;i++)T[gi][i]=tr?5*b[i%5]+a[i/5]:5*a[i/5]+b[i%5];gi++;
 }}while(next_permutation(b+1,b+4));}while(next_permutation(a+1,a+4));
 for(int i=0;i<25;i++){g[i]=A[i/5]+8*A[i%5];
  for(int j=0;j<6;j++)if(g[i]>>j&1)en[i]|=1ull<<(5*j);}
 for(int i=0;i<32768;i++)for(int j=0;j<3;j++)for(int h=0;h<3;h++)
  decod[i]|=((i>>(5*j+h))&1)<<(6*h+j);
 Layers r{};r[0]=1;build(0,0,0,0,0,1,r);
 int nu=0;for(auto &h:H)for(int bi:h.ids)if(bi>=0){
  auto &b=B[bi];nu+=b.a.size();
  for(auto &n:b.chunks)b.summary.absorb(n);
  h.summary.absorb(b.summary);
 }
 if(nu!=3268760)return 2;
 printf("U index: %d sets, %zu affine hulls, %zu (hull,XOR) buckets\n",nu,H.size(),B.size());fflush(stdout);
 auto start=chrono::steady_clock::now();vector<unsigned char>seen(1u<<25);
 W vv=0,closed=0,pairs=0,full=0,pruned=0,miss=0,reps=0;bool complete=true;
 for(I hmask=(1u<<12)-1;hmask<=ALL;){
  I V=ALL^hmask,low=hmask&-hmask,nxt=hmask+low;hmask=nxt|(((nxt^hmask)/low)>>2);
  if(seen[V])continue;
  if(!(reps%64)&&chrono::duration<double>(chrono::steady_clock::now()-start).count()>251){complete=false;break;}
  int mult=0;for(int j=0;j<72;j++){I m=0;
   for(I z=ALL^V;z;z&=z-1)m|=1u<<T[j][bit(z)];
   m^=ALL;if(!seen[m]){seen[m]=1;mult++;}
  }
  vv+=mult;reps++;
  int pos[13],n=0;for(I z=V;z;z&=z-1)pos[n++]=bit(z);
  W Z[2][128]={};for(int a=0;a<2;a++)for(int i=1;i<(a?128:64);i++)
   Z[a][i]=Z[a][i&(i-1)]+en[pos[(a?6:0)+bit(i)]];
  W F[14][64]={};vector<Pkt>P;
  for(int i=0;i<128;i++)for(int j=0;j<64;j++){
   W z=Z[1][i]+Z[0][j];
   int sig=decod[z&32767]|(decod[(z>>15)&32767]<<3);
   int w=pc(i)+pc(j),u=sig&63,s=(sig>>6)&63;
   F[w][u]|=1ull<<s;
   if(!u && !(w&1))P.push_back({I((i<<6)|j),w,s,(sig>>12)&63});
  }
  Layers opts[13]{};bool done[13]={};int remain=13;
  for(auto p:P){Layers add{};
   for(int k=0;k<=10;k++){
    int f=(48-p.w-4*k)/2;
    if(f>=0&&f<=13)add[k]=sx(F[f][p.s],p.c^p.s);
   }
   for(I ds=8191^p.mask;ds;ds&=ds-1){
    int d=bit(ds);if(done[d])continue;
    for(int k=0;k<=10;k++)if((opts[d][k]|=add[k])==~W(0)||(!k&&(opts[d][0]&1))){
     done[d]=true;remain--;break;
    }
   }if(!remain)break;
  }
  bool all=true;I bad[13]={};
  for(int d=0;d<13;d++){
   pairs+=mult;if(done[d]){full+=mult;continue;}
   int j=0;while(j<d&&(done[j]||opts[j]!=opts[d]))j++;
   bad[d]=j==d?findmiss(opts[d],V):bad[j];
   if(!bad[d])pruned+=mult;
   else{
    if(!miss)printf("restricted miss V=%u d=%d U=%u\n",V,pos[d],bad[d]);
    all=false;miss+=mult;
   }
  }
  if(all)closed+=mult;
 }
 printf("t=10 complete=%d completed_reps=%llu labeled_V=%llu all_losses_closed_V=%llu V,d=%llu full=%llu index_closed=%llu restricted_miss=%llu bucket_visits=%llu item_scans=%llu\n",complete,
 (unsigned long long)reps,(unsigned long long)vv,(unsigned long long)closed,(unsigned long long)pairs,
 (unsigned long long)full,(unsigned long long)pruned,(unsigned long long)miss,
 (unsigned long long)visits,(unsigned long long)scans);
}
'''
with TemporaryDirectory() as d:
    p=Path(d)/'index.cpp'; e=Path(d)/'index'
    p.write_text(src)
    subprocess.run([shutil.which("g++") or "clang++","-O3","-march=native","-std=c++17",str(p),"-o",str(e)],check=True)
    subprocess.run([str(e)],check=True)
```
