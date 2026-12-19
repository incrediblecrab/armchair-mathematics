```python
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess

src=r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <vector>
using namespace std;
using U=uint32_t;using V=array<short,32>;using Mat=array<V,32>;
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
    if(i==5){if(!left){V v={};for(int m=1;m<32;m++)v[m]=v[m&(m-1)]+p[__builtin_ctz(m)];bank[b].push_back(v);}return;}
    int t=p[i];for(int k=t;k<=left;k+=8){p[i]=k;self(self,i+1,left-k);}p[i]=t;
   };rec(rec,0,48);
  }
  stable_sort(bank[b].begin(),bank[b].end(),[](const V&x,const V&y){
   int s=0;for(int i=1;i<=16;i*=2)s+=x[i]*x[i]-y[i]*y[i];return s<0;
  });
 }
 assert(bank[4].size()==280&&bank[0].size()==595);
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
bool pairOK(const Mat& cap,int ba,int bb){
 const V* cols[600];int nc=0;
 for(auto &c:bank[bb]){
  int fail=0;for(int j=1;j<32;j++)fail|=(c[j]>cap[31][j]);if(!fail)cols[nc++]=&c;
 }
 if(!nc)return false;
 V rowsMax;for(int i=0;i<32;i++)rowsMax[i]=cap[i][31];
 for(auto &r:bank[ba]){
  int fail=0;for(int i=1;i<32;i++)fail|=(r[i]>rowsMax[i]);if(fail)continue;
  V bounds;bounds.fill(48);
  for(int i=1;i<32;i++){
   short k=48-r[i];if(k==48)continue;
   for(int j=0;j<32;j++)bounds[j]=min<short>(bounds[j],k+cap[i][j]);
  }
  for(int v=0;v<nc;v++){
   auto &c=*cols[v];int bad=0;for(int j=0;j<32;j++)bad|=(c[j]>bounds[j]);
   if(!bad)return true;
  }
 }return false;
}
struct Tester{
 U H;int h,depth=0,local=0,limit=0;
 long long nodes=0,half=0,full=0,miss=0,root=0;
 bool timed=false,printed=false;Clock::time_point deadline;
 // Fixed high cells always contribute 5. A remaining cell of hi can add 2.
 // Remaining low cells contribute 0,1,3; exactly a must be nonempty.
 // Exactly t of the free high or nonempty free low cells must add 2.
 bool dfs(U hi,U low,U activeLow,U upgraded,int a,int t,int d){
  int nh=pc(hi),nl=pc(low);if(t<0||t>nh+a||a<0||a>nl)return true;
  if((++nodes%64)==0 && Clock::now()>deadline)timed=true;
  if(timed||++local>limit)return false;
  depth=max(depth,d);
  if(!a){low=0;nl=0;}
  if(!t){hi=0;nh=0;}
  else if(t==nh+a){upgraded|=hi;t-=nh;hi=0;nh=0;}
  Mat cap;
  for(int i=0;i<32;i++)for(int j=0;j<32;j++){
   U r=rect[i][j];int x=pc(r&hi),y=max(0,a-(nl-pc(r&low)));
   cap[i][j]=5*pc(r&H)+pc(r&activeLow)+2*pc(r&upgraded)+y+2*max(0,t-(nh+a-x-y));
  }
  if(pairOK(cap,4,4)){++half;root+=d==0;return true;}
  if(d==0||d%3==0||nh+nl<8){
   bool ok=true;int br=0,bc=0;
   for(int i=0;i<4&&ok;i++)for(int j=0;j<4&&ok;j++)
    if(!pairOK(cap,i,j)){ok=false;br=i;bc=j;}
   if(ok){++full;root+=d==0;return true;}
   if(!hi&&!low){
    ++miss;if(!printed){printf("EXACT EVEN MISS H=%x low_active=%x upgraded=%x minus=%d,%d\n",H,activeLow,upgraded,br,bc);fflush(stdout);printed=true;}return false;
   }
  }
  U free=low|hi,pick=0;int best=-100000;
  for(U z=free;z;z&=z-1){
   U bit=z&-z;int k=__builtin_ctz(bit),i=1<<(k/5),j=1<<(k%5);
   // Low-cell decisions also resolve the seven holes.
   int score=-(cap[i][31]+cap[31][j])+((low&bit)?10:0);
   if(score>best)best=score,pick=bit;
  }
  assert(pick);
  if(hi&pick)
   return dfs(hi^pick,low,activeLow,upgraded,a,t,d+1)&&
          dfs(hi^pick,low,activeLow,upgraded|pick,a,t-1,d+1);
  return dfs(hi,low^pick,activeLow,upgraded,a,t,d+1)&&
         dfs(hi,low^pick,activeLow|pick,upgraded,a-1,t,d+1)&&
         dfs(hi,low^pick,activeLow|pick,upgraded|pick,a-1,t-1,d+1);
 }
};
int main(){
 init();
 for(int h:{8,13,9,12,10,11}){
  auto oo=orbits(h);Tester s;s.h=h;
  int N=oo.size(),proved=0;long long weight=0,total=0;
  for(auto p:oo)total+=p.second;
  vector<char> done(N);
  s.deadline=Clock::now()+chrono::seconds(40);
  for(int lim:{1,48,1500,10000000}){
   s.limit=lim;int visited=0;
   for(int j=0;j<N;j++){
    if(Clock::now()>s.deadline)break;
    int t=(j*1009LL)%N;
    if(done[t])continue;
    auto [H,w]=oo[t];s.H=H;s.local=0;++visited;
    if(s.dfs(H,ALL^H,0,0,18-h,33-2*h,0)){done[t]=1;++proved;weight+=w;}
   }
   printf("h=%d limit=%d visited=%d proved=%d/%d labeled=%lld/%lld accumulated_nodes=%lld root=%lld half_leaves=%lld full_leaves=%lld exact_misses=%lld depth=%d\n",
    h,lim,visited,proved,N,weight,total,s.nodes,s.root,s.half,s.full,s.miss,s.depth);fflush(stdout);
   if(proved==N||Clock::now()>s.deadline)break;
  }
 }
}
'''
with TemporaryDirectory(prefix="egz_h_") as d:
    p=Path(d)/"h.cpp"
    p.write_text(src)
    exe=p.with_suffix("")
    subprocess.run(["g++","-O3","-march=native","-std=c++17",str(p),"-o",str(exe)],check=True)
    subprocess.run([str(exe)],check=True,timeout=275)
```
