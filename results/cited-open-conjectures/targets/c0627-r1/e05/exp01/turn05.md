```python
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess

src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <vector>
using namespace std;
using U=uint32_t;
using V=array<short,32>;
using Clock=chrono::steady_clock;
const U ALL=(1u<<25)-1;
int pc(U x){return __builtin_popcount(x);}
U rect[32][32],tr[5][32];
vector<V> bank[5];
void init(){
 for(int i=0;i<32;i++)for(int j=0;j<32;j++)
  for(int a=0;a<5;a++)if(i>>a&1)rect[i][j]|=U(j)<<(5*a);
 for(int i=0;i<5;i++)for(int v=0;v<32;v++)for(int j=0;j<5;j++)
  if(v>>j&1)tr[i][v]|=1u<<(5*j+i);
 for(int b=0;b<5;b++){
  for(int a=0;a<8;a++){
   if(b==4 && a!=0 && a!=4)continue;
   array<int,5> p;
   for(int i=0;i<5;i++)p[i]=((i==4?-2:i==b?-1:1)*a+16)%8;
   auto rec=[&](auto&&self,int i,int left)->void{
    if(i==5){
     if(left)return;
     V v={};for(int m=1;m<32;m++)v[m]=v[m&(m-1)]+p[__builtin_ctz(m)];
     bank[b].push_back(v);return;
    }
    int t=p[i];for(int k=t;k<=left;k+=8){p[i]=k;self(self,i+1,left-k);}p[i]=t;
   };rec(rec,0,48);
  }
  stable_sort(bank[b].begin(),bank[b].end(),[](const V&x,const V&y){
   int s=0;for(int i=1;i<=16;i*=2)s+=x[i]*x[i]-y[i]*y[i];return s<0;
  });
 }
 assert(bank[4].size()==280);
}
vector<pair<U,int>> orbits(int n){
 vector<unsigned char> seen(1u<<25);
 vector<pair<U,int>> out;
 for(U x=(1u<<n)-1;x<=ALL;){
  if(!seen[x]){
   vector<U> st={x};seen[x]=1;int wt=0;
   while(st.size()){
    U y=st.back();st.pop_back();++wt;
    auto put=[&](U z){if(!seen[z]){seen[z]=1;st.push_back(z);}};
    for(int i=0;i<3;i++){
     U t=((y>>(5*i))^(y>>(5*i+5)))&31;put(y^(t<<(5*i))^(t<<(5*i+5)));
     t=((y>>i)^(y>>(i+1)))&0x108421u;put(y^(t<<i)^(t<<(i+1)));
    }
    U z=0;for(int i=0;i<5;i++)z|=tr[i][(y>>(5*i))&31];put(z);
   }out.push_back({x,wt});
  }
  U t=x&-x,z=x+t;x=z+(((x^z)/t)>>2);
 }
 return out;
}
struct Tester{
 U heavy;
 int h,v,u,depth=0;
 long long nodes=0,rootHalf=0,rootFull=0,exactFull=0,miss=0,fullcalls=0;
 Clock::time_point deadline;
 bool timed=false,printed=false;
 using Mat=array<V,32>;
 Mat hc;
 void setheavy(U x){
  heavy=x;
  for(int i=0;i<32;i++)for(int j=0;j<32;j++)hc[i][j]=v*pc(x&rect[i][j]);
 }
 bool pairOK(const Mat& cap,int ba,int bb){
  vector<const V*> cols;
  for(auto &c:bank[bb]){
   bool ok=true;for(int j=1;j<32;j++)if(c[j]>cap[31][j]){ok=false;break;}
   if(ok)cols.push_back(&c);
  }
  if(cols.empty())return false;
  for(auto &r:bank[ba]){
   bool ok=true;for(int i=1;i<32;i++)if(r[i]>cap[i][31]){ok=false;break;}
   if(!ok)continue;
   V bounds;bounds.fill(48);
   for(int i=1;i<32;i++){
    short k=48-r[i];if(k==48)continue;
    for(int j=0;j<32;j++)bounds[j]=min<short>(bounds[j],k+cap[i][j]);
   }
   for(auto p:cols){
    int fail=0;for(int j=0;j<32;j++)fail|=((*p)[j]>bounds[j]);
    if(!fail)return true;
   }
  }return false;
 }
 bool dfs(U yes,U free,int left,int d){
  if((++nodes%128)==0 && Clock::now()>deadline){timed=true;return false;}
  depth=max(depth,d);int n=pc(free);
  if(left==n){yes|=free;free=0;n=left=0;}
  if(!left){free=0;n=0;}
  Mat cap;
  for(int i=0;i<32;i++)for(int j=0;j<32;j++){
   U r=rect[i][j];
   cap[i][j]=hc[i][j]+u*(pc(r&yes)+max(0,left-(n-pc(r&free))));
  }
  if(pairOK(cap,4,4)){rootHalf+=!d;return true;}
  if(d==0||!n||n<=5){
   ++fullcalls;bool all=true;int badR=0,badC=0;
   for(int a=0;a<4&&all;a++)for(int b=0;b<4&&all;b++)
    if(!pairOK(cap,a,b)){all=false;badR=a;badC=b;}
   if(all){rootFull+=!d;exactFull+=!n;return true;}
   if(!n){
    ++miss;
    if(!printed){printf("EXACT NO EVEN WITNESS h=%d v=%d u=%d heavy=%07x light=%07x minusRow=%d minusCol=%d\n",h,v,u,heavy,yes,badR,badC);fflush(stdout);printed=true;}
    return false;
   }
  }
  // Prefer testing cells in the sparsest heavy rows and columns.
  U pick=0;int best=-10000;
  for(U z=free;z;z&=z-1){
   U bit=z&-z;int k=__builtin_ctz(bit),i=1<<(k/5),j=1<<(k%5);
   int score=-3*(pc(heavy&rect[i][31])+pc(heavy&rect[31][j]))-
             pc(yes&rect[i][31])-pc(yes&rect[31][j]);
   if(score>best)best=score,pick=bit;
  }
  return dfs(yes,free^pick,left,d+1)&&dfs(yes|pick,free^pick,left-1,d+1);
 }
};
int main(){
 init();printf("half bank %zu, full bank %zu\n",bank[4].size(),bank[0].size());
 // Y has cap v on h heavy cells and cap u on 18-h other cells.
 // The last templates also test componentwise minorants of admissible histograms.
 for(auto job:vector<array<int,4>>{{11,7,1,85},{15,5,3,35},{14,5,1,40},{10,7,1,35},{11,5,3,40}}){
  auto [h,v,u,seconds]=job;auto oo=orbits(h);
  Tester s;s.h=h;s.v=v;s.u=u;s.deadline=Clock::now()+chrono::seconds(seconds);
  long long wt=0,tot=0;for(auto p:oo)tot+=p.second;
  int done=0,proved=0;bool halted=false;
  for(auto [heavy,w]:oo){
   if(Clock::now()>s.deadline){halted=true;break;}
   s.setheavy(heavy);
   bool ok=s.dfs(0,ALL^heavy,18-h,0);
   if(s.timed){halted=true;break;}
   ++done;if(ok){wt+=w;++proved;}
  }
  printf("h=%d v=%d u=%d cores_exhausted=%d/%zu universally_certified=%d labeled_cores_certified=%lld/%lld nodes=%lld root_half=%lld root_full_extra=%lld leaf_full_extra=%lld exact_misses=%lld depth=%d timed=%d\n",
   h,v,u,done,oo.size(),proved,wt,tot,s.nodes,s.rootHalf,s.rootFull,s.exactFull,s.miss,s.depth,halted);fflush(stdout);
 }
}
'''
with TemporaryDirectory(prefix="egz_layers_") as d:
    p=Path(d)/"layers.cpp"
    p.write_text(src)
    exe=p.with_suffix("")
    subprocess.run(["g++","-O3","-march=native","-std=c++17",str(p),"-o",str(exe)],check=True)
    subprocess.run([str(exe)],check=True,timeout=282)
```
