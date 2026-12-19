```python
from pathlib import Path
import subprocess, time

work = Path("/tmp/egz-puncture-h2nn72lb")
assert (work/"kernels.bin").stat().st_size == 679054*9
src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <fstream>
#include <vector>
using namespace std;
using U=uint64_t;
struct Bits {U a[4]{};};
bool overlaps(const Bits&x,const Bits&y){
 return (x.a[0]&y.a[0]) || (x.a[1]&y.a[1]) || (x.a[2]&y.a[2]) || (x.a[3]&y.a[3]);
}
struct Node {
 int par=-1,j=0,cost=0,loss=0,m0=9;
 unsigned code=0;
 array<int,18> exact{};
};
int main(){
 vector<Node> nodes(1);
 for(size_t i=0;i<nodes.size();i++){
  Node p=nodes[i];
  if(p.cost==4)continue;
  for(int j=p.j;j<10;j++){
   int old=(p.code>>(2*j))&3;if(old==2)continue;
   Node q;q.par=i;q.j=j;q.cost=p.cost+1;q.loss=old+1;
   q.m0=max(9,5+3*q.cost);q.code=p.code+(1u<<(2*j));nodes.push_back(q);
  }
 }
 assert(nodes.size()==891);
 U totals[18]={};
 for(auto &p:nodes){
  int dp[13]={1};
  for(int j=0;j<10;j++){
   int loss=p.code>>(2*j)&3,nx[13]={};
   for(int d=3*loss;d<=min(7,3*loss+2);d++)
    for(int s=d;s<=12;s++)nx[s]+=dp[s-d];
   copy(nx,nx+13,dp);
  }
  for(int m=9;m<=17;m++){p.exact[m]=dp[m-5];totals[m]+=p.exact[m];}
 }
 const int expected[]={715,2002,5005,11440,24300,48520,91828,165760,286780};
 for(int m=9;m<=17;m++)assert(totals[m]==U(expected[m-9]));
 int dig[243][5],wt[243]={},pw[]={1,3,9,27,81};
 unsigned char dots[243][243];
 Bits allowed[243][3]{};
 for(int v=0;v<243;v++)for(int j=0;j<5;j++)wt[v]+=(dig[v][j]=v/pw[j]%3);
 for(int x=0;x<243;x++)for(int v=0;v<243;v++){
  int z=0;for(int j=0;j<5;j++)z+=dig[x][j]*dig[v][j];
  z%=3;dots[x][v]=z;
  for(int loss=1;loss<=2;loss++)if(z<=2-loss)
   allowed[x][loss].a[v/64]|=U(1)<<(v%64);
 }
 int directAt[21],eitherAt[21];
 for(int s=0;s<=20;s++){
  int L=3*s;
  directAt[s]=L<=45?max(9,45-L):18;
  eitherAt[s]=min(directAt[s],max({9,22-L,L-1}));
 }
 ifstream f("kernels.bin",ios::binary);
 ofstream out("screen-misses.bin",ios::binary);
 vector<Bits> cap(nodes.size());
 for(U&x:cap[0].a)x=~U(0);
 U dPat[18]{},dExact[18]{},bPat[18]{},bExact[18]{},massExact[18]{};
 int affected[18]{},anyClass=0;
 U records=0,mass=0;
 for(unsigned id=0;id<679054;id++){
  unsigned char tail[5];uint32_t aut=0;
  f.read((char*)tail,5);f.read((char*)&aut,4);assert(f&&aut&&3628800%aut==0);
  U orbit=3628800/aut;mass+=orbit;
  int cols[10];for(int j=0;j<5;j++){cols[j]=pw[j];cols[5+j]=tail[j];}
  Bits direct[18]{},either[18]{};
  for(int v=0;v<243;v++){
   int s=wt[v];for(int j=0;j<5;j++)s+=dots[tail[j]][v];
   U bit=U(1)<<(v%64);
   if(directAt[s]<=17)direct[directAt[s]].a[v/64]|=bit;
   if(eitherAt[s]<=17)either[eitherAt[s]].a[v/64]|=bit;
  }
  for(int m=10;m<=17;m++)for(int w=0;w<4;w++){
   direct[m].a[w]|=direct[m-1].a[w];either[m].a[w]|=either[m-1].a[w];
  }
  bool seen[18]{},any=false;
  for(size_t i=0;i<nodes.size();i++){
   const Node&p=nodes[i];Bits& b=cap[i];
   if(i){const Bits& a=allowed[cols[p.j]][p.loss];
    for(int w=0;w<4;w++)b.a[w]=cap[p.par].a[w]&a.a[w];
   }
   if(overlaps(b,direct[p.m0]))continue;
   int dm=p.m0;
   while(dm<=17&&!overlaps(b,direct[dm])){
    dPat[dm]++;dExact[dm]+=p.exact[dm];dm++;
   }
   int bm=p.m0;
   while(bm<dm&&!overlaps(b,either[bm])){
    assert(p.exact[bm]>0);bPat[bm]++;bExact[bm]+=p.exact[bm];
    massExact[bm]+=orbit*p.exact[bm];seen[bm]=any=true;bm++;
   }
   if(bm>p.m0){
    // Miss exactly for m0 <= m < bm, for all exact caps of this triple-cap code.
    uint32_t rec[]={id,p.code,(uint32_t)bm};
    out.write((char*)rec,sizeof(rec));records++;
   }
  }
  anyClass+=any;for(int m=9;m<=17;m++)affected[m]+=seen[m];
 }
 out.close();assert(out&&mass==1506472167928ULL);
 printf("all %zu cap-loss masks tested on 679054 anchored kernel classes\n",nodes.size());
 printf("m  direct-miss-masks  direct-miss-exact  both-miss-masks  both-miss-exact  affected-classes  both-miss-exact-labeled-mass\n");
 for(int m=9;m<=17;m++)printf("%d %llu %llu %llu %llu %d %llu\n",m,
  (unsigned long long)dPat[m],(unsigned long long)dExact[m],
  (unsigned long long)bPat[m],(unsigned long long)bExact[m],affected[m],
  (unsigned long long)massExact[m]);
 printf("distinct affected classes %d; compressed miss records %llu\n",anyClass,(unsigned long long)records);
}
'''
(work/"screen.cpp").write_text(src)
t=time.monotonic()
subprocess.run(["g++","-O3","-std=c++17","screen.cpp","-o","screen"],cwd=work,check=True)
subprocess.run(["./screen"],cwd=work,check=True)
print("miss file bytes:", (work/"screen-misses.bin").stat().st_size,
      "seconds:",round(time.monotonic()-t,1))
```
