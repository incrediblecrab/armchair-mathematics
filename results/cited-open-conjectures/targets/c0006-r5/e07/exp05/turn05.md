```python
from pathlib import Path
import shutil, subprocess, tempfile

src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdio>
#include <vector>
using namespace std;
using V = unsigned char __attribute__((vector_size(16)));
inline V mx(V a,V b){return a>b?a:b;}
inline V mn(V a,V b){return a<b?a:b;}
inline V rep(int a){V v={};return v+(unsigned char)a;}
struct Cell {V near[11],far[11],free;};
using W=array<int,11>;
bool blue(int x,int y){int d=abs(x-y);return x==11||d<=3||d>=8;}

// Given the multiset and the incoming endpoint type x, each bound counts
// additional vertices. "Near" means the fixed extreme is on the side
// from which we must next take; "far" means it is on the opposite side.
void test(W w,int target,bool verify=false){
 int stride[11],size=1,n=0;
 for(int i=0;i<11;i++){stride[i]=size;size*=w[i]+1;n+=w[i];}
 vector<vector<int>> layer(n+1);vector<int> ix(size);
 vector<unsigned short> active(size),twice(size);
 int dig[11]={},k=0;
 for(int id=0;id<size;id++){
  ix[id]=layer[k].size();layer[k].push_back(id);
  for(int j=0;j<11;j++){
   if(dig[j])active[id]|=1<<j;
   if(dig[j]>=2)twice[id]|=1<<j;
  }
  if(id+1<size)for(int j=0;;j++){
   ++dig[j];++k;
   if(dig[j]<=w[j])break;
   k-=dig[j];dig[j]=0;
  }
 }
 V mask[11]={};for(int z=0;z<11;z++)for(int x=0;x<12;x++)mask[z][x]=blue(x,z)?255:0;
 vector<Cell> last(1);
 for(int k=1;k<=n;k++){
  vector<Cell> cur(layer[k].size());
  for(int id:layer[k]){
   Cell &c=cur[ix[id]];
   int ys[11],num=0;
   const Cell *prev[11];
   for(int bits=active[id];bits;bits&=bits-1){
    int z=__builtin_ctz(bits);
    ys[num++]=z;prev[z]=&last[ix[id-stride[z]]];
   }
   V an=rep(99),af=an;
   for(int iz=0;iz<num;iz++){
    int z=ys[iz];const Cell &p=*prev[z];
    V a=mx(p.free,rep(1+p.free[z])&mask[z]),b=p.free;
    if(k==1)b=a;
    else {
     V near_look=rep(99),opposite_look=near_look,far_look=near_look;
     for(int iy=0;iy<num;iy++){
      int y=ys[iy];if(y==z&&!(twice[id]>>y&1))continue;
      const Cell &q=*prev[y];
      // Near z, inspect its immediate successor y. Skip z, or
      // take z and start from the opposite side with y now far.
      near_look=mn(near_look,mx(p.near[y],rep(1+p.far[y][z])&mask[z]));
      // Near z, inspect the opposite extreme y. Discard y, or
      // skip/take z while retaining the information about y.
      opposite_look=mn(opposite_look,mx(q.near[z],
                    mx(p.far[y],rep(1+p.near[y][z])&mask[z])));
      // Far z, inspect the near extreme y. Discard z, skip y,
      // or take y (the next near extreme after that is z).
      far_look=mn(far_look,mx(p.near[y],
                    mx(q.far[z],rep(1+q.near[z][y])&mask[y])));
     }
     a=mx(a,mx(near_look,opposite_look));b=mx(b,far_look);
    }
    c.near[z]=a;c.far[z]=b;an=mn(an,a);af=mn(af,b);
   }
   c.free=mx(an,af);
  }
  last.swap(cur);
 }
 const Cell &c=last[0];
 if(verify){
  vector<int> s;
  for(int x=0;x<11;x++)for(int j=0;j<w[x];j++)s.push_back(x);
  do{
   for(int x=0;x<12;x++){
    int best=0;
    for(int bits=1;bits<(1<<n);bits++){
     int i=0,j=n-1,b=bits,y=x,h=0;bool right=false;
     while(b){
      int t;
      if(right){while(!(b>>j&1))--j;t=j--;}
      else {while(!(b>>i&1))++i;t=i++;}
      if(!blue(y,s[t]))break;
      y=s[t];++h;b^=1<<t;right=!right;
     }
     best=max(best,h);
    }
    assert(c.free[x]<=best&&c.near[s.front()][x]<=best&&c.far[s.back()][x]<=best);
   }
  }while(next_permutation(s.begin(),s.end()));
  puts("endpoint bounds checked against every order and subset of small multiset");return;
 }
 printf("N=%d target=%d guaranteed left-start length=%d\n",n,target,c.free[11]);
 printf("guarantees conditional on first type:");for(auto v:c.near)printf(" %d",v[11]);puts("");
 printf("guarantees conditional on last type: ");for(auto v:c.far)printf(" %d",v[11]);puts("");
 // Both actual extremes known: discard either one, or take the
 // leftmost one with the last now near. Re-evaluate the size n-1
 // cells would give this too; the per-extreme results are sufficient here.
 fflush(stdout);
}
int main(){
 test({2,1,0,0,1,1,0,0,1,0,0},4,true);
 vector<W> W0={{5,1,6,1,6,1,6,1,6,1,1},{5,6,1,1,6,1,6,1,6,1,1},
 {1,1,6,6,1,1,6,6,1,1,5},{8,7,1,1,8,7,1,1,7,1,1},
 {8,1,7,1,8,1,7,1,7,1,1},{7,2,7,1,7,1,7,2,7,1,1}};
 for(int i=0;i<6;i++)test(W0[i],i<3?15:18);
}
'''
with tempfile.TemporaryDirectory() as td:
    p=Path(td)
    (p/"s.cpp").write_text(src)
    subprocess.run([shutil.which("g++") or "clang++","-std=c++17","-O3","-march=native",
                    str(p/"s.cpp"),"-o",str(p/"s")],check=True)
    try:
        subprocess.run([str(p/"s")],check=True,timeout=275)
    except subprocess.TimeoutExpired:
        print("Time limit; only completed vectors reported.")
```
