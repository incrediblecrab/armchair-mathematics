```python
import os, shutil, subprocess, tempfile
from pathlib import Path

src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <vector>
using namespace std;
using U=unsigned;
using Clock=chrono::steady_clock;
struct Search {
 int n=0,l,sl,w[11],rem[11],s[52],deg[11]={},blue[11]={};
 U rows=0,cols=0,cm[52][52]={};
 long long nodes=0,leaf=0,ap=0,inner=0,outer=0,rankbad=0,forced=0;
 int deep=0; bool halted=false,found=false;
 Clock::time_point end;
 vector<int> tight;
 Search(const array<int,11>& a,int ell,int sec):l(ell){
  int edges=0;
  for(int x=0;x<11;x++){w[x]=rem[x]=a[x];n+=a[x];}
  for(int x=0;x<11;x++)for(int y=0;y<11;y++){
   int d=(x+11-y)%11;
   if(d<4||d>7){blue[x]|=1<<y;deg[x]+=w[y];}
   else if(x<y) edges+=w[x]*w[y];
  }
  sl=edges-(n-l+2)*(n-l+1)/2;
  for(int t=1;t<=l-2;t++)
   ((t%2==l%2)?cols:rows)|=1u<<(t-1);
  for(int m=1;m<(1<<11);m++){
   int size=0;bool ok=true;
   for(int x=0;x<11;x++)if(m>>x&1){
    size+=w[x];ok&=(m&~blue[x])==0;
   }
   if(ok&&size==l-1)tight.push_back(m);
  }
  end=Clock::now()+chrono::seconds(sec);
 }
 bool ranks(int i){
  for(int m:tight){
   int q=0,unknown=0,seq[52]={};
   for(int x=0;x<11;x++)if(m>>x&1){
    q+=rem[x];if(rem[x])unknown|=1<<x;
   }
   int h=q;
   for(int j=i;j<n;j++)if(m>>s[j]&1)seq[++h]=1<<s[j];
   assert(h==l-1);
   int p=q;
   for(int j=i;j<n;j++){
    int x=s[j];
    if(m>>x&1){p++;continue;}
    int r=p+1,poss=0;
    for(int u:{l+1-r,l+2-r})if(u>=1&&u<=l&&u!=r){
     int k=u-(u>r);
     poss|=k<=q?unknown:seq[k];
    }
    if(!(poss&~blue[x]))return false;
   }
   // An unseen outsider can have any rank 1..q+1, but a
   // partner in the known clique suffix must have the right type.
   for(int x=0;x<11;x++)if(rem[x]&&!(m>>x&1)){
    bool ok=false;
    for(int r=1;r<=q+1&&!ok;r++)
     for(int u:{l+1-r,l+2-r})if(u>=1&&u<=l&&u!=r){
      int k=u-(u>r);
      if((k<=q?unknown:seq[k])&~blue[x])ok=true;
     }
    if(!ok)return false;
   }
  }
  return true;
 }
 // Relax the unseen prefix to a guaranteed subsequence: all its
 // vertices from one blue clique, retaining only common blue edges.
 bool guaranteed(int i){
  for(int start=0;start<11;start++)for(int len=1;len<=4;len++){
   int m=0,q=0,B=2047;
   for(int h=0;h<len;h++){int x=(start+h)%11;
    if(rem[x]){m|=1<<x;q+=rem[x];B&=blue[x];}
   }
   if(q<1||q+n-i<l)continue;
   if(!(rem[start]&&rem[(start+len-1)%11]))continue;
   U col[52];copy(cm[i]+i,cm[i]+n,col+i);
   // Columns belonging to prepended clique vertices must also be processed.
   for(int z=1;z<=q;z++){
    int a=i-z;U row=rows;
    for(int j=a+1;j<n;j++)if(j<i||(B>>s[j]&1)){
     U f=row|col[j];
     if(!f)return true;
     U bit=f&-f;row&=~bit;col[j]&=~bit;
    }
    col[a]=cols;
   }
  }
  return false;
 }
 void dfs(int i,int used,int out){
  if(halted||found)return;
  ++nodes;deep=max(deep,n-i);
  if((nodes&16383)==0&&Clock::now()>=end){halted=true;return;}
  if(i==0){++leaf;found=true;printf("ZERO-CANDIDATE ");for(int j=0;j<n;j++)printf("%X",s[j]);puts("");return;}
  --i;
  for(int x=0;x<11&&!halted&&!found;x++)if(rem[x]){
   s[i]=x;rem[x]--;
   int after=0;for(int y=0;y<11;y++)if(blue[x]>>y&1)after+=w[y]-rem[y];
   --after;
   int before=deg[x]-1-after;
   int a=(l-1)/2,b=(l-2)/2;
   int out2=out+max(0,min({a,i,n-i})-before)
               +max(0,min({b,n-1-i,i})-after);
   if(out2>sl){outer++;rem[x]++;continue;}
   U row=rows;cm[i][i]=cols;
   bool fail=false;
   for(int j=i+1;j<n;j++){
    U c=cm[i+1][j];
    if(blue[x]>>s[j]&1){
     U f=row|c;
     if(!f){fail=true;break;}
     U bit=f&-f;row&=~bit;c&=~bit;
    }
    cm[i][j]=c;
   }
   if(fail){ap++;rem[x]++;continue;}
   int use2=used+__builtin_popcount(row&((1u<<min(n-i-1,l-2))-1));
   int off=use2;
   if(off<=sl&&i<=l){
    int avail[11]={};
    for(int k=0;k<11;k++)for(int y=0;y<11;y++)if(blue[k]>>y&1)avail[k]+=rem[y];
    for(int j=i;j<n;j++)off+=max(0,__builtin_popcount(cm[i][j]&((1u<<min(j,l-2))-1))-avail[s[j]]);
   }
   if(off>sl)inner++;
   else if(!ranks(i))rankbad++;
   else if(n-i>=5 && guaranteed(i))forced++;
   else dfs(i,use2,out2);
   rem[x]++;
  }
 }
};
int main(){
 vector<array<int,11>> a={
  {5,1,6,1,6,1,6,1,6,1,1},{5,6,1,1,6,1,6,1,6,1,1},{1,1,6,6,1,1,6,6,1,1,5}};
 for(int v=0;v<3;v++){
  Search t(a[v],15,65);t.dfs(t.n,0,0);
  printf("35 case %d %s nodes %lld depth %d leaves %lld prunes outer/inner/AP/rank/forced %lld %lld %lld %lld %lld\n",
   v+1,t.found?"candidate":t.halted?"incomplete":"EXHAUSTED",t.nodes,t.deep,t.leaf,t.outer,t.inner,t.ap,t.rankbad,t.forced);
  fflush(stdout);
 }
}
'''
with tempfile.TemporaryDirectory() as td:
    p=Path(td)
    (p/"s.cpp").write_text(src)
    cc=shutil.which("g++") or shutil.which("clang++")
    if cc:
        subprocess.run([cc,"-std=c++17","-O3",str(p/"s.cpp"),"-o",str(p/"s")],check=True)
        subprocess.run([str(p/"s")],check=True,timeout=240)
    else:
        print("No C++ compiler available")
```
