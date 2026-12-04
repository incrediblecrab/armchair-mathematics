```python
import shutil, subprocess, tempfile
from pathlib import Path

src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <vector>
using namespace std;
using B=unsigned char;
using U=unsigned;
using Clock=chrono::steady_clock;

struct Search {
 int ell,n=0,sl,w[11],st[11],sz=1,full,D[11]={},word[52]={},code[52]={};
 bool blue[11][11]={};
 array<B,16> mask[11]={};
 vector<array<B,16>> F;
 vector<int> tight;
 U rows=0,cols=0;
 long long nodes=0,ext=0,loss=0,rk=0,complete=0;
 int depth=0;bool stop=false,found=false;
 Clock::time_point end;
 Search(array<int,11> W,int e):ell(e){
  int edges=0;
  for(int x=0;x<11;x++){
   n+=w[x]=W[x];st[x]=sz;sz*=w[x]+1;
  }
  full=sz-1;
  for(int x=0;x<11;x++)for(int y=0;y<11;y++){
   int d=abs(x-y);
   if((blue[x][y]=d<4||d>7)){mask[y][x]=255;D[x]+=w[y];}
   else if(x<y)edges+=w[x]*w[y];
  }
  sl=edges-(n-ell+2)*(n-ell+1)/2;
  for(int t=1;t<=ell-2;t++)((t%2==ell%2)?cols:rows)|=1u<<(t-1);
  for(int m=1;m<2048;m++){
   int k=0;bool ok=true;
   for(int x=0;x<11;x++)if(m>>x&1){
    k+=w[x];for(int y=0;y<x;y++)if((m>>y&1)&&!blue[x][y])ok=false;
   }
   if(k==e-1&&ok)tight.push_back(m);
  }
  F.resize(sz);int d[11]={};
  // F[id][x] is a guaranteed number of vertices that can be appended
  // to endpoint x, with the next vertex taken from the required side.
  // Read the extreme type y on that side: skip it or take it if blue.
  for(int id=1;id<sz;id++){
   int k=0;while(++d[k]>w[k]){d[k]=0;k++;}
   auto &v=F[id];v.fill(100);
   for(int y=0;y<11;y++)if(d[y]){
    const auto &p=F[id-st[y]];B t=p[y]+1;
    for(int x=0;x<16;x++)
     v[x]=min(v[x],max(p[x],B(mask[y][x]&t)));
   }
  }
  printf("N=%d slack=%d full extension guarantees",n,sl);
  for(int x=0;x<11;x++)printf(" %d",F[full][x]);puts("");fflush(stdout);
 }
 bool ranks(int a,int b,const int *rem){
  for(int m:tight){
   int seq[52]={},q=0,mid=0,p=0;
   for(int x=0;x<11;x++)if(m>>x&1){q+=rem[x];if(rem[x])mid|=1<<x;}
   for(int i=0;i<a;i++)if(m>>word[i]&1)seq[++p]=1<<word[i];
   for(int t=0;t<q;t++)seq[++p]=mid;
   for(int j=b;j<n;j++)if(m>>word[j]&1)seq[++p]=1<<word[j];
   assert(p==ell-1);
   int pos=0;
   for(int i=0;i<n;i++){
    if(i==a){pos+=q;if(b>a){i=b-1;continue;}}
    int x=word[i];
    if(m>>x&1){++pos;continue;}
    int r=pos+1,can=0;
    for(int u:{ell+1-r,ell+2-r})if(u>=1&&u<=ell&&u!=r)
     can|=seq[u-(u>r)];
    bool ok=false;
    for(int z=0;z<11;z++)if((can>>z&1)&&!blue[x][z]){ok=true;break;}
    if(!ok)return false;
   }
  }
  return true;
 }
 struct State {B path[52]={};U slot[52]={};int side[2][11]={};};
 void dfs(int a,int b,int *rem,const State &p,int in,int out){
  if(found||stop)return;
  ++nodes;depth=max(depth,n-b+a);
  if((nodes&8191)==0&&Clock::now()>=end){stop=true;return;}
  if(a==b){
   ++complete;
   // Direct exact counts before publishing a threshold word.
   unsigned long long L[52][52]={},R[52][52]={},NL[52][52],NR[52][52];
   for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)L[i][j]=R[i][j]=blue[word[i]][word[j]];
   for(int t=3;t<=ell;t++){
    memset(NL,0,sizeof NL);memset(NR,0,sizeof NR);
    for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)if(blue[word[i]][word[j]])
     for(int h=i+1;h<j;h++){NL[i][j]+=R[h][j];NR[i][j]+=L[i][h];}
    memcpy(L,NL,sizeof L);memcpy(R,NR,sizeof R);
   }
   unsigned long long num=0;for(auto &row:L)for(auto z:row)num+=z;
   assert(!num);
   int tri=0;for(int i=0;i<n;i++)for(int j=0;j<i;j++)for(int k=0;k<j;k++)
    tri+=!blue[word[i]][word[j]]&&!blue[word[i]][word[k]]&&!blue[word[j]][word[k]];
   assert(!tri);printf("ZERO blue AP=%llu red triangles=%d word=",num,tri);
   for(int i=0;i<n;i++)printf("%X",word[i]);puts("");found=true;return;
  }
  bool left=a<=n-b;
  int i=left?a:b-1,side=!left;
  for(int x=0;x<11&&!found&&!stop;x++)if(rem[x]){
   word[i]=x;
   code[i]=st[x]+(left?(a?code[i-1]:0):(b<n?code[b]:0));
   State t=p;B cur=left?1:0;bool fail=false;
   for(int z=0;z<(left?n-b:a);z++){
    int j=left?n-1-z:z,y=word[j];
    if(!blue[x][y])continue;
    int id=full-code[i]-code[j];
    B u=cur?cur+1:0,v=p.path[j]?p.path[j]+1:0;
    if((u&&u+F[id][y]>=ell)||(v&&v+F[id][x]>=ell)){fail=true;break;}
    cur=max(cur,v);t.path[j]=max(t.path[j],u);
   }
   if(fail){++ext;continue;}
   t.path[i]=cur;
   int earlier=0;for(int y=0;y<11;y++)if(blue[x][y])earlier+=p.side[side][y];
   int before=left?earlier:D[x]-1-earlier,after=D[x]-1-before;
   int out2=out+max(0,min({(ell-1)/2,i,n-i})-before)
               +max(0,min({(ell-2)/2,n-1-i,i})-after);
   if(out2>sl){++loss;continue;}
   t.side[side][x]++;
   // Finish this new column in the prefix, or new row in the suffix,
   // by the alternating inner deletion; its missing slots are final.
   U s=left?cols:rows;
   for(int z=1;z<=(left?a:n-b);z++){
    int j=left?i-z:i+z;
    if(!blue[x][word[j]])continue;
    U f=s|t.slot[j];if(!f){fail=true;break;}
    U bit=f&-f;s&=~bit;t.slot[j]&=~bit;
   }
   if(fail){++ext;continue;}
   int in2=in+__builtin_popcount(s&((1u<<min(ell-2,left?i:n-1-i))-1));
   if(in2>sl){++loss;continue;}
   t.slot[i]=left?rows:cols;
   --rem[x];
   int aa=a+left,bb=b-!left;
   if(!ranks(aa,bb,rem))++rk;
   else dfs(aa,bb,rem,t,in2,out2);
   ++rem[x];
  }
 }
 void run(int sec){
  int rem[11];copy(w,w+11,rem);State p;end=Clock::now()+chrono::seconds(sec);
  dfs(0,n,rem,p,0,0);
  printf("%s nodes=%lld depth=%d extension=%lld deletion=%lld rank=%lld complete=%lld\n",
    found?"FOUND":stop?"INCOMPLETE":"EXHAUSTED",nodes,depth,ext,loss,rk,complete);fflush(stdout);
 }
};
int main(){
 vector<array<int,11>> A={{5,1,6,1,6,1,6,1,6,1,1},{5,6,1,1,6,1,6,1,6,1,1},
 {1,1,6,6,1,1,6,6,1,1,5},{8,7,1,1,8,7,1,1,7,1,1},{8,1,7,1,8,1,7,1,7,1,1},
 {7,2,7,1,7,1,7,2,7,1,1}};
 for(int k=0;k<6;k++){Search s(A[k],k<3?15:18);s.run(k<3?48:30);if(s.found)break;}
}
'''
with tempfile.TemporaryDirectory() as td:
    p=Path(td)
    (p/"s.cpp").write_text(src)
    subprocess.run([shutil.which("g++") or "clang++","-std=c++17","-O3",
                    str(p/"s.cpp"),"-o",str(p/"s")],check=True)
    subprocess.run([str(p/"s")],check=True,timeout=284)
```
