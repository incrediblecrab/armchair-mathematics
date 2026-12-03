```python
from pathlib import Path
from tempfile import mkdtemp
from time import monotonic
import subprocess, shutil, hashlib, gzip

# A stronger necessary condition than "six owners": at least six PERFECT
# red neighbours of 25. Indeed d_R(v)=14-delta(v), sum(delta)<=8.
# At most sum(delta)-delta(25) red neighbours of 25 can be imperfect.
# Each perfect neighbour has TWO disjoint blue 7-cliques as its entire
# red neighbourhood. Enumerate their possible ordered placements jointly.
work = Path(mkdtemp(prefix="mc4-ap8-perfect-stars-"))
src = r'''
#include <algorithm>
#include <array>
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <cstring>
using namespace std;
using U=uint32_t;
U bit(int i){return 1u<<i;}
int pc(U x){return __builtin_popcount(x);}
int fst(U x){return __builtin_ctz(x);}
const U ALL=(1u<<25)-1;
U arc(int i,int j){return (bit(j)-1)&~(bit(i+1)-1);}
struct Graph{
 U B[25]={},R[25]={};
 void blue(int i,int j){B[i]|=bit(j);B[j]|=bit(i);}
 void red(int i,int j){R[i]|=bit(j);R[j]|=bit(i);}
};
// Mark exactly the edges that could close an AP8 using six existing
// blue edges. Inner and outer witnesses occupy disjoint open intervals.
void blockers(int n,const U *B,U *hit){
 int L[26][26]={},Q[26][26]={},o[26][26]={},e[26][26]={};
 memset(hit,0,25*sizeof(U));
 for(int i=0;i<n;i++)L[i][i]=Q[i][i]=1;
 for(int d=1;d<n;d++)for(int i=0;i+d<n;i++){
  int j=i+d;bool z=B[i]&bit(j);
  L[i][j]=max(L[i][j-1],z?1+Q[i+1][j]:1);
  Q[i][j]=max(Q[i+1][j],z?1+L[i][j-1]:1);
 }
 for(int d=n-1;d;d--)for(int i=0;i+d<n;i++){
  int j=i+d;
  int a=max(1,o[i][j+1]),b=i?e[i-1][j]:0;
  if(j+1<n&&(B[i]&bit(j+1))&&e[i][j+1])a=max(a,1+e[i][j+1]);
  if(i&&(B[i-1]&bit(j)))b=max(b,1+o[i-1][j]);
  o[i][j]=a;e[i][j]=b;
  if(min(a,7)+Q[i+1][j]>=8||(b&&min(b,6)+L[i][j-1]>=8)){
   hit[i]|=bit(j);hit[j]|=bit(i);
  }
 }
}
bool projected(int n,Graph &g){
 U univ=bit(n)-1,hit[25];
 while(true){
  Graph old=g;
  for(int i=0;i<n;i++)for(int j=i+1;j<n;j++){
   U in=arc(i,j),out=univ&~(in|bit(i)|bit(j)),c=g.R[i]&g.R[j];
   if((c&in)&&(c&out))return false;
   U ban=(c&in)?out:(c&out)?in:0;
   for(U q=g.R[i]&ban;q;q&=q-1)g.blue(j,fst(q));
   for(U q=g.R[j]&ban;q;q&=q-1)g.blue(i,fst(q));
  }
  blockers(n,g.B,hit);
  int cost=0;
  for(int i=0;i<n;i++){
   g.R[i]|=hit[i];
   if((g.B[i]&g.R[i])||pc(g.R[i])>14)return false;
   cost+=max(0,pc(g.B[i])-10);
  }
  if(cost>8)return false;
  if(!memcmp(&g,&old,sizeof(g)))return true;
 }
}
int p,v,h,w,sk[15],rid[25],ownrank,first,slots[16];
Graph base;
long long templates,placements,kept,byv[25],bycost[9],gapfail;
FILE *fout;
struct Type{bool ok;U blue,red;};
Type ty[15][2];
U templB[15],templR[15];
int labels[15],typecount[15];
// Testing BOTH possible sides separately gives forced red and blue
// adjacencies to the skeleton, without guessing a side in the output.
void make_types(const Graph&small){
 for(int t=0;t<15;t++)for(int s=0;s<2;s++){
  Graph a;
  auto lift=[&](int i){return i+(i>=t);};
  for(int i=0;i<15;i++)for(int j=i+1;j<15;j++){
   if(small.B[i]&bit(j))a.blue(lift(i),lift(j));
   if(small.R[i]&bit(j))a.red(lift(i),lift(j));
  }
  int vv=lift(h);
  a.blue(vv,t);
  for(int i=0;i<15;i++)if(i!=h){
   int k=lift(i);bool inside=min(vv,t)<k&&k<max(vv,t);
   if(inside!=bool(s))a.blue(t,k);
  }
  Type z={projected(16,a),0,0};
  if(z.ok)for(int i=0;i<15;i++){
   if(a.B[t]&bit(lift(i)))z.blue|=bit(i);
   if(a.R[t]&bit(lift(i)))z.red|=bit(i);
  }
  ty[t][s]=z;
 }
}
void evaluate(int vabs){
 placements++;
 U Rmask=0,Cmask=0,Brow[25],Rrow[25];
 memcpy(Brow,base.B,sizeof(Brow));memcpy(Rrow,base.R,sizeof(Rrow));
 for(int k=0;k<15;k++){
  int i=labels[k];
  if(k!=h)Rmask|=bit(i);
  if(k!=h && ((w>>(k-(k>h)))&1)==((w>>13)&1))Cmask|=bit(i);
  for(U a=templB[k];a;a&=a-1)Brow[i]|=bit(labels[fst(a)]);
  for(U a=templR[k];a;a&=a-1)Rrow[i]|=bit(labels[fst(a)]);
 }
 if(!(Cmask&bit(p))||fst(Cmask)!=p)return;
 for(int t=0;t<15;t++)if(typecount[t]){
  for(int x=labels[t]-typecount[t];x<labels[t];x++){
   U forcedB=0x7fff,forcedR=0x7fff;
   bool any=false;
   for(auto z:ty[t])if(z.ok){
    bool ok=true;
    for(U q=z.blue;q&&ok;q&=q-1)ok=!(Rrow[x]&bit(labels[fst(q)]));
    for(U q=z.red;q&&ok;q&=q-1)ok=!(Brow[x]&bit(labels[fst(q)]));
    if(ok){any=true;forcedB&=z.blue;forcedR&=z.red;}
   }
   if(!any)return;
   for(U q=forcedB;q;q&=q-1){
    int i=labels[fst(q)];Brow[x]|=bit(i);Brow[i]|=bit(x);
   }
   for(U q=forcedR;q;q&=q-1){
    int i=labels[fst(q)];Rrow[x]|=bit(i);Rrow[i]|=bit(x);
   }
  }
 }
 int cost=0;
 for(int i=0;i<25;i++){
  if((Brow[i]&Rrow[i])||pc(Rrow[i])>14)return;
  cost+=max(0,pc(Brow[i])-10);
 }
 if(cost>8)return;
 Graph g;memcpy(g.B,Brow,sizeof(Brow));memcpy(g.R,Rrow,sizeof(Rrow));
 if(!projected(25,g))return;
 // Six distinct perfect red neighbours of 25 are necessary. A possible
 // one is red to p and 25 and may not already have eleven blue edges.
 U eligible=0;
 for(int x=p+1;x<19;x++)
  if(!(g.B[x]&(bit(p)|bit(24)))&&pc(g.B[x])<=10)eligible|=bit(x);
 if(pc(eligible)<6)return;
 // Every actually perfect vertex's red neighbourhood has a perfect
 // matching: it is bipartite on 14 vertices, with independence <=7.
 // At v this in particular rules out an isolated red incidence.
 for(U q=Rmask;q;q&=q-1){
  int i=fst(q);
  if(!(Rmask&~(g.B[i]|bit(i))))return;
 }
 kept++;byv[vabs]++;cost=0;
 for(int i=0;i<25;i++)cost+=max(0,pc(g.B[i])-10);
 bycost[cost]++;
 // A fixed-width, reproducible tuple: exact star plus the distinguished
 // seven-clique containing p and 25. No choices for other stars are frozen.
 uint32_t rec[3]={(U)vabs+1,Rmask,Cmask};
 if(fwrite(rec,sizeof(uint32_t),3,fout)!=3)abort();
}
void place(int t,int pos,int left,int vabs){
 if(t==15){if(!left)evaluate(vabs);return;}
 int stop=left,start=0;
 if(t==14)start=stop=left; // last skeleton position must be vertex 25
 if(t==first)start=stop=p-pos;
 if(start<0||stop>left)return;
 for(int k=start;k<=stop;k++){
  if(k&&!ty[t][0].ok&&!ty[t][1].ok){gapfail++;continue;}
  int j=pos+k;
  if(t==h && (j<=p || j>=19 || (base.B[p]&bit(j)) || (base.B[24]&bit(j))))continue;
  if(t!=h && t!=first && j==p)continue;
  if(t<h && j>=19)continue;
  if(t<first && j>=p)continue;
  if(t==h)vabs=j;
  if(t!=h && vabs>=0 && (base.B[vabs]&bit(j)))continue;
  if(t==h){
   bool bad=false;
   for(int a=0;a<t;a++)if(base.B[j]&bit(labels[a]))bad=true;
   if(bad)continue;
  }
  labels[t]=j;typecount[t]=k;
  place(t+1,j+1,left-k,vabs);
 }
}
int main(int argc,char**argv){
 p=atoi(argv[1])-1;fout=fopen(argv[2],"wb");if(!fout)return 2;
 int rank[7][2]={{0,7},{1,7},{1,6},{2,6},{2,5},{3,5},{3,4}};
 for(int i=0;i<24;i++)for(int j=i+1;j<25;j++){
  bool possible=false;
  for(auto &ab:rank)if(i>=ab[0]&&j-i>=ab[1]-ab[0]&&24-j>=7-ab[1])possible=true;
  if(!possible&&!(j==24&&i<p))base.blue(i,j);
 }
 base.blue(p,24);
 for(int i=0;i<p;i++){base.red(i,24);base.blue(i,p);}
 for(h=1;h<=13;h++)for(w=0;w<(1<<14);w++){
  if(pc(w)!=7)continue;
  int same=(w>>13)&1,fi=0;while(((w>>fi)&1)!=same)fi++;
  first=fi+(fi>=h);
  if(first>p)continue;
  Graph small;
  for(int i=0;i<15;i++)for(int j=i+1;j<15;j++){
   if(i==h||j==h){small.red(i,j);continue;}
   int a=i-(i>h),b=j-(j>h);
   if(i<h&&h<j)swap(a,b);
   if(!((w>>a&1)&&!(w>>b&1)))small.blue(i,j);
  }
  if(!projected(15,small))continue;
  templates++;
  memcpy(templB,small.B,15*sizeof(U));memcpy(templR,small.R,15*sizeof(U));
  make_types(small);
  place(0,0,10,-1);
 }
 fclose(fout);
 printf("p=%d oriented templates=%lld completed placements=%lld retained=%lld\n",p+1,templates,placements,kept);
 printf("by owner v=1..25:");for(auto k:byv)printf(" %lld",k);puts("");
 printf("by forced degree deficit 0..8:");for(auto k:bycost)printf(" %lld",k);puts("");
}
'''
(work/"stars.cc").write_text(src)
cc=shutil.which("c++") or shutil.which("g++")
subprocess.run([cc,"-O3","-std=c++17",str(work/"stars.cc"),"-o",str(work/"stars")],check=True)
print("Artifacts",work,"source SHA256",hashlib.sha256(src.encode()).hexdigest(),flush=True)
start=monotonic()
for p in (2,1):
    out=work/f"p{p}.stars"
    left=270-(monotonic()-start)
    if left<5:break
    try:
        subprocess.run([str(work/"stars"),str(p),str(out)],check=True,timeout=left)
    except subprocess.TimeoutExpired:
        print("p",p,"partial enumeration only",flush=True)
        break
    import numpy as np
    dat=np.fromfile(out,dtype=np.uint32).reshape(-1,3)
    print("p",p,"distinct (owner,red-neighbourhood,seven-clique) triples",
          len(np.unique(dat,axis=0)),"owner/clique pairs",len(np.unique(dat[:,[0,2]],axis=0)),
          "table SHA256",hashlib.sha256(out.read_bytes()).hexdigest(),
          "elapsed",round(monotonic()-start,1),flush=True)
    if len(dat)<60:print(dat.tolist(),flush=True)
```
