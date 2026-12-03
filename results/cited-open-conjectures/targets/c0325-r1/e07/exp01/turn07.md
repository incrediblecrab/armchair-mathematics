```python
import subprocess, tempfile
from pathlib import Path

# Type (1,9,9), with seven red points and p on one line L.
# Send the other two red points to the horizontal and vertical points at
# infinity; normalize L to y=x. Their joining line meets L at p (case 0)
# or at a red point (case 1): otherwise each has eight off-p red secants,
# leaving only one of the nine blues to witness unsafety.
#
# The finite red diagonal marks D occur exactly once among the x coordinates
# and exactly once among the y coordinates of finite blues. In each list the
# two remaining entries coincide, because each red point at infinity must
# own a blue secant. Write e,f for these extra x,y values. They are outside
# D and cannot be the finite p, but e=f is allowed. No blue is on y=x or
# at (e,f): such a point would own no red secant.
src=r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdio>
#include <vector>
#include <cstdint>
using namespace std;
using V=vector<int>;
using U=uint64_t;
struct Pt{int x,y;};
int n,m,K,pid,ex,ey,mode;
V D,marks,X,Y;
vector<Pt> pt;
int id[12][12], cand[100][100],side[100][100][12];
U counts[2][4]{};
int shown[2]{};
int sg(int x){return (x>0)-(x<0);}
int step(int x,int y,int i){return int(i<x)-int(i<y);}
// Nonzero sign certifies the same strict sign for all choices of positive
// gaps between consecutive coordinates. Zero means undetermined or identically zero.
int detsign(Pt a,Pt b,Pt c){
 bool pos=false,neg=false;
 for(int i=0;i<K-1;i++)for(int j=i;j<K-1;j++){
  int z=step(a.x,c.x,i)*step(b.y,c.y,j)-step(a.y,c.y,i)*step(b.x,c.x,j);
  if(i!=j)z+=step(a.x,c.x,j)*step(b.y,c.y,i)-step(a.y,c.y,j)*step(b.x,c.x,i);
  pos|=z>0; neg|=z<0;
 }
 return pos==neg?0:pos?1:-1;
}
int parallel(Pt a,Pt b){
 bool pos=false,neg=false;
 for(int i=0;i<K-1;i++){int z=step(a.x,b.x,i)-step(a.y,b.y,i);pos|=z>0;neg|=z<0;}
 return pos==neg?0:pos?1:-1;
}
// For a fixed blue point A, its lines to all other blues must be owned by
// the horizontal/vertical red directions, or by diagonal marks (including
// the direction of L). To compare two diagonal owners use homogeneous
// coordinates O_d=(d,d,1), O_inf=(1,1,0). For B on A O write
// B-A=lambda*(O_xy-O_z*A). The sign of lambda is known from x alone.
bool local(const V& G,int h){
 int P=G[h],ds[10]{},who[10]{},len=0;Pt a=pt[P];
 for(int Q:G)if(Q!=P&&pt[Q].x!=a.x&&pt[Q].y!=a.y){
  ds[len]=cand[P][Q];who[len++]=Q;
 }
 int sz=len;
 int able[10][10][10]{};
 for(int i=0;i<len;i++)for(int j=i+1;j<len;j++){
  int B=who[i],C=who[j];
  int sig=detsign(pt[B],pt[C],a);
  for(int v=0;v<=m;v++)if(ds[i]>>v&1)for(int w=0;w<=m;w++)if(ds[j]>>w&1){
   // det(O_v-A,O_w-A)=(w-v)*(a.y-a.x) with reversed sign:
   // (v-x)(w-y)-(v-y)(w-x)=(w-v)*(y-x).
   int expected=sg(w-v)*sg(a.y-a.x)*side[P][B][v]*side[P][C][w];
   if(!sig||expected==sig){
    able[i][j][v]|=1<<w;able[j][i][w]|=1<<v;
   }
  }
 }
 auto dfs=[&](auto&&self,int used)->bool{
  if(__builtin_popcount((unsigned)used)==sz)return true;
  int i=-1;
  for(int j=0;j<len;j++)if(!(used>>j&1)&&(i<0||__builtin_popcount((unsigned)ds[j])<__builtin_popcount((unsigned)ds[i])))i=j;
  for(int b=ds[i];b;b&=b-1){int v=__builtin_ctz((unsigned)b);
   int saved[10];copy(ds,ds+len,saved);bool ok=true;
   for(int j=0;j<len;j++)if(j!=i&&!(used>>j&1)){
    ds[j]&=able[i][j][v];if(!ds[j])ok=false;
   }
   if(ok&&self(self,used|(1<<i)))return true;
   copy(saved,saved+len,ds);
  }
  return false;
 };
 return dfs(dfs,0);
}
void run(){
 pt.clear();
 for(int x:X)for(int y:Y)if(x!=y&&!(x==ex&&y==ey)){
  if(find_if(pt.begin(),pt.end(),[&](Pt t){return t.x==x&&t.y==y;})==pt.end()){
   id[x][y]=pt.size();pt.push_back({x,y});
  }
 }
 for(int i=0;i<(int)pt.size();i++)for(int j=0;j<(int)pt.size();j++){
  Pt a=pt[i],b=pt[j];int mask=0;
  if(a.x!=b.x&&a.y!=b.y){
   for(int v=0;v<m;v++){int d=marks[v];
    if(d==a.x||d==a.y||d==b.x||d==b.y)continue;
    if(!detsign(a,b,{d,d})){
     mask|=1<<v;side[i][j][v]=sg(b.x-a.x)*sg(d-a.x);
    }
   }
   if(!parallel(a,b)){mask|=1<<m;side[i][j][m]=sg(b.x-a.x);}
  }
  cand[i][j]=mask;
 }
 V G(n);
 do{
  bool ok=true;
  for(int i=0;i<n;i++){
   if((Y[i]==X[i])||(X[i]==ex&&Y[i]==ey)||(i&&Y[i-1]==Y[i]&&X[i-1]>=X[i])){
    ok=false;break;
   }
   G[i]=id[X[i]][Y[i]];
  }
  if(!ok)continue;
  counts[mode][0]++;
  int possible=0;
  for(int i=0;i<n&&ok;i++)for(int j=0;j<i;j++){
   if(X[i]==X[j]||Y[i]==Y[j])continue;
   int t=cand[G[i]][G[j]];if(!t){ok=false;break;}possible|=t;
  }
  if(!ok)continue;
  counts[mode][1]++;
  // In case 0 every finite diagonal red needs a finite blue pair. In
  // case 1 the one blue at infinity can itself belong to a witnessing pair.
  if(!mode && (possible&((1<<m)-1))!=((1<<m)-1))continue;
  counts[mode][2]++;
  for(int i=0;i<n&&ok;i++)ok=local(G,i);
  if(!ok)continue;
  counts[mode][3]++;
  if(shown[mode]++<2){
   printf("surviving order pattern case %d p=%d e,f=%d,%d marks",mode,pid,ex,ey);
   for(int d:marks)printf(" %d",d);
   printf(" blue rank-coordinate pairs");for(int i=0;i<n;i++)printf(" (%d,%d)",X[i],Y[i]);puts("");fflush(stdout);
  }
 }while(next_permutation(X.begin(),X.end()));
}
int main(){
 // The seven finite diagonal marks are D in case 0, D union {p} in case 1.
 // Ordered rank coordinates enumerate both e=f and e!=f. Positions of
 // the blue at infinity in case 1 are not assumed or discretized.
 m=7;
 for(mode=0;mode<2;mode++){
  n=9-mode;
  for(int equal=0;equal<2;equal++){
   K=m+(equal?1:2);
   for(ex=0;ex<K;ex++)for(ey=0;ey<K;ey++)if((ex==ey)==bool(equal)){
    marks.clear();for(int k=0;k<K;k++)if(k!=ex&&k!=ey)marks.push_back(k);
    assert((int)marks.size()==m);
    for(int pidx=-1;pidx<m;pidx++){
     if((pidx>=0)!=bool(mode))continue;
     pid=pidx<0?-1:marks[pidx];D=marks;
     if(mode)D.erase(D.begin()+pidx);
     X=Y=D;X.push_back(ex);X.push_back(ex);Y.push_back(ey);Y.push_back(ey);
     sort(X.begin(),X.end());sort(Y.begin(),Y.end());
     run();
    }
   }
  }
  printf("case %d: ordered-patterns, all pairs have possible owner, witness-union, all local pencils = ",mode);
  for(auto c:counts[mode])printf(" %llu",(unsigned long long)c);puts("");fflush(stdout);
 }
}
'''
with tempfile.TemporaryDirectory() as d:
    s=Path(d)/'grid.cpp'; e=Path(d)/'grid'
    s.write_text(src)
    subprocess.run(['g++','-O3','-std=c++17',str(s),'-o',str(e)],check=True)
    subprocess.run([str(e)],check=True)
```
