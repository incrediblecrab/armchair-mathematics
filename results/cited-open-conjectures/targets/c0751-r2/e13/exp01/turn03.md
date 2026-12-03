```python
from itertools import combinations
from functools import lru_cache
from collections import Counter
import os, shutil, subprocess, tempfile

# Couple the pencils through ALL colors on a hypothetical projective line H.
# A shape is the ordered list of spatial level sizes of H. In a planar
# sweep inside its levels, every color swaps two disjoint adjacent pairs.
# Collapsing those two pairs gives 10 quotient sites. The event at H in
# their pencil is known: reverse each complete level, with these two sites
# marked heavy. Require an actual combinatorial continuation to reversal.
# Feed unsupported shapes back into EVERY pencil, not just the first event.
src = r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <map>
#include <set>
#include <vector>
#include <cassert>
using namespace std;
using U=uint64_t;
using P=array<int,10>;
using V=vector<int>;
int fac[13],idx[10][10],rv[512][10],after[512],heavy[45][2];
U backmap[512][6][256];
int rankp(const P &p){
 int seen=0,r=0;
 for(int i=0;i<9;i++){
  int x=p[i];
  r+=(x-__builtin_popcount(seen & ((1<<x)-1)))*fac[9-i];
  seen|=1<<x;
 }
 return r;
}
struct Move {int i,j,m,h;};
struct Shape {V s; vector<Move> moves; int size,edges,maxpart;};
map<V,int> id;
vector<Shape> shapes;
int sid[512][45];
void init(){
 fac[0]=1;for(int i=1;i<=12;i++)fac[i]=fac[i-1]*i;
 int n=0;
 for(int i=0;i<10;i++)for(int j=i+1;j<10;j++){
  heavy[n][0]=i;heavy[n][1]=j;idx[i][j]=idx[j][i]=n++;
 }
 for(int m=0;m<512;m++){
  for(int l=0;l<10;){
   int r=l;while(m&(1<<r))r++;
   for(int i=l;i<=r;i++)rv[m][i]=l+r-i;
   l=r+1;
  }
  P q;copy(rv[m],rv[m]+10,q.begin());after[m]=rankp(q);
  for(int i=0;i<10;i++)for(int j=i+1;j<10;j++){
   int b=idx[i][j], k=idx[rv[m][i]][rv[m][j]];
   backmap[m][b/8][1<<(b%8)]=U(1)<<k;
  }
  for(int k=0;k<6;k++)for(int x=1;x<256;x++)
   if(x&(x-1))backmap[m][k][x]=backmap[m][k][x&(x-1)]|backmap[m][k][x&-x];
  for(int h=0;h<45;h++){
   sid[m][h]=-1;
   int t=__builtin_popcount(m);
   if(t!=2 && t!=4 && t!=6)continue;
   V s;int w=0,E=0, i0=-1,j0=-1,pos=0;
   for(int i=0;i<10;i++){
    int a=1+(i==heavy[h][0] || i==heavy[h][1]);
    if(i==heavy[h][0])i0=pos;
    if(i==heavy[h][1])j0=pos;
    pos+=a;w+=a;
    if(!(m&(1<<i))){s.push_back(w);E+=w*(w-1)/2;w=0;}
   }
   if(E%2)continue;
   if(!id.count(s)){
    int k=shapes.size();id[s]=k;
    int size=1;
    for(int a:s)size*=fac[a];
    shapes.push_back({s,{},size,E,*max_element(s.begin(),s.end())});
   }
   int k=id[s];sid[m][h]=k;
   shapes[k].moves.push_back({i0,j0,m,h});
  }
 }
}
U translate(int m,U t){
 U b=0;
 for(int j=0;j<6 && t;j++,t>>=8)b|=backmap[m][j][t&255];
 return b;
}
// Unlabelled move types indexed by positions; increasing-order labels
// enforce that every site pair crosses exactly once in the half turn.
bool insweep(const Shape &s,const vector<Move> &moves){
 if(moves.empty())return false;
 vector<int8_t> memo(s.size,-1);
 array<int,12> p;for(int i=0;i<12;i++)p[i]=i;
 auto dfs=[&](auto &self)->bool{
  int rank=0,off=0;
  for(int n:s.s){
   int z=0,seen=0;
   for(int k=0;k<n;k++){
    int x=p[off+k]-off;
    z+=(x-__builtin_popcount(seen&((1<<x)-1)))*fac[n-1-k];
    seen|=1<<x;
   }
   rank=rank*fac[n]+z;off+=n;
  }
  if(rank==s.size-1)return true;
  if(memo[rank]>=0)return memo[rank];
  for(auto a:moves){
   int i=a.i,j=a.j;
   if(p[i]>p[i+1]||p[j]>p[j+1])continue;
   swap(p[i],p[i+1]);swap(p[j],p[j+1]);
   bool good=self(self);
   swap(p[i],p[i+1]);swap(p[j],p[j+1]);
   if(good){memo[rank]=1;return true;}
  }
  memo[rank]=0;return false;
 };
 return dfs(dfs);
}
int main(){
 init();
 int K;
 while(cin>>K){
  vector<char> live(shapes.size());
  for(int i=0;i<(int)live.size();i++)live[i]=(shapes[i].maxpart<=K);
  int it=0;
  while(true){
   // An event also needs a simultaneous two-swap sweep in its levels,
   // with the given heavy pair already used as the vertical color.
   // The full inside sweep below is stronger than testing the unmarked
   // row sizes alone, though this relaxation need not be stretchable.
   U allow[512]={};
   for(int m=0;m<512;m++)for(int h=0;h<45;h++)
    if(sid[m][h]>=0 && live[sid[m][h]])allow[m]|=U(1)<<h;
   vector<int> moves[512];
   for(int a=0;a<512;a++)for(int m=a;m;m=(m-1)&a)
    if(allow[m])moves[a].push_back(m);
   vector<U> f(fac[10]);
   constexpr U all=(U(1)<<45)-1;
   f.back()=all;
   P p={9,8,7,6,5,4,3,2,1,0};
   for(int r=fac[10]-2;r>=0;r--){
    prev_permutation(p.begin(),p.end());
    int a=0;for(int i=0;i<9;i++)a|=(p[i]<p[i+1])<<i;
    U acc=0;
    for(int m:moves[a]){
     if(!(allow[m]&~acc))continue;
     P q;for(int i=0;i<10;i++)q[i]=p[rv[m][i]];
     U t=f[rankp(q)];
     acc|=translate(m,t)&allow[m];
     if(acc==all)break;
    }
    f[r]=acc;
   }
   vector<char> next=live;
   map<int,int> byK; map<pair<int,int>,int> byline;
   for(int k=0;k<(int)live.size();k++)if(live[k]){
    auto &s=shapes[k];vector<Move> opts;
    for(auto g:s.moves){
     int i=heavy[g.h][0],j=heavy[g.h][1];
     int h1=idx[rv[g.m][i]][rv[g.m][j]];
     if((f[after[g.m]]>>h1)&1)opts.push_back(g);
    }
    if(!insweep(s,opts))next[k]=0;
    else {byK[s.maxpart]++;byline[{(int)s.s.size(),s.edges/2}]++;}
   }
   cout<<"K "<<K<<" iteration "<<++it<<" ordered shapes "
       <<count(live.begin(),live.end(),1)<<" -> "<<count(next.begin(),next.end(),1)
       <<" by largest component";
   for(auto [k,v]:byK)cout<<" "<<k<<":"<<v;
   cout<<"\n";
   if(next==live){
    cout<<"fixed-point (levels,colors):counts";
    for(auto [x,v]:byline)cout<<" ("<<x.first<<","<<x.second<<"):"<<v;
    cout<<"\n";
    // Only the ordinary shape can initiate the distinguished anchor line.
    int ord=0;
    for(int k=0;k<(int)live.size();k++)if(live[k]&&shapes[k].edges==4)ord++;
    cout<<"ordered ordinary shapes "<<ord<<"\n";
    break;
   }
   live.swap(next);
  }
 }
}
'''
compiler = shutil.which('g++') or shutil.which('clang++')
assert compiler
with tempfile.TemporaryDirectory() as td:
    path=os.path.join(td,'coupled.cpp')
    with open(path,'w') as f:
        f.write(src)
    exe=os.path.join(td,'coupled')
    subprocess.run([compiler,'-std=c++17','-O3',path,'-o',exe],check=True)
    subprocess.run([exe],input=b'4\n5\n9\n',check=True)
```
