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
#include <immintrin.h>
#include <unordered_map>
#include <vector>
using namespace std;
using Clock=chrono::steady_clock;
using V=unsigned char __attribute__((vector_size(16)));
using W=array<int,11>;
V rep(int x){V a={};return a+(unsigned char)x;}
V hi(V a,V b){return a>b?a:b;}
V lo(V a,V b){return a<b?a:b;}
bool blue(int x,int y){int d=abs(x-y);return d<=3||d>=8;}
struct Entry{V a[3];};
struct Key{
 V l,r;int id,z,b;
 bool operator==(const Key& v)const{
  return id==v.id&&z==v.z&&b==v.b&&!memcmp(&l,&v.l,16)&&!memcmp(&r,&v.r,16);
 }
};
struct Hash{
 size_t operator()(const Key& k)const{
  uint64_t a[2],b[2];memcpy(a,&k.l,16);memcpy(b,&k.r,16);
  uint64_t h=k.id*0x85ebca6bull+k.z*17+k.b;
  for(uint64_t u:{a[0],a[1],b[0],b[1]})h=(h^u)*0x9e3779b97f4a7c15ull+(h>>31);
  return h^(h>>27);
 }
};
struct Budget{};
struct Engine{
 W w;int n=0,e,sz=1,st[11],bm[11]={},index[2048],letter[11],wild;
 V bmvec[11]={},take[11][3]={};
 vector<Entry> F;vector<unsigned short> active;vector<int> masks;
 unordered_map<Key,bool,Hash> memo;
 int horizon;long long calls=0,cap;Clock::time_point end;
 Engine(W v,int target):w(v),e(target){
  fill(index,index+2048,-1);
  for(int x=0;x<11;x++){
   st[x]=sz;sz*=w[x]+1;n+=w[x];
   for(int y=0;y<11;y++)if(blue(x,y)){bm[x]|=1<<y;bmvec[x][y]=255;}
  }
  for(int s=0;s<2048;s++){
   int m=0;for(int x=0;x<11;x++)if(s>>x&1)m|=bm[x];
   if(index[m]<0){index[m]=masks.size();masks.push_back(m);}
  }
  assert(masks.size()<=48);wild=index[2047];
  for(int x=0;x<11;x++){
   letter[x]=index[bm[x]];
   for(int j=0;j<int(masks.size());j++)if(masks[j]>>x&1)take[x][j/16][j%16]=255;
  }
  F.resize(sz);active.resize(sz);
  int d[11]={};
  for(int id=1;id<sz;id++){
   int t=0;while(++d[t]>w[t]){d[t]=0;t++;}
   auto &v=F[id];for(V &a:v.a)a=rep(99);
   for(int x=0;x<11;x++)if(d[x]){
    active[id]|=1<<x;
    const auto &p=F[id-st[x]];
    V a=rep(1+p.a[letter[x]/16][letter[x]%16]);
    for(int j=0;j<3;j++)v.a[j]=lo(v.a[j],hi(p.a[j],a&take[x][j]));
   }
  }
 }
 int f(int id,int m)const{return F[id].a[m/16][m%16];}
 // s[x] is an already attainable path length if the next selected
 // vertex is taken from this side and has type x. Every threshold set
 // of s is a union of blue neighbourhoods (or the full alphabet).
 bool one(int id,V s)const{
  if(!id)return false;
  int lim=max(1,e+1-f(id,wild));
  unsigned m=_mm_movemask_epi8((__m128i)(s>=rep(lim)))&2047;
  while(m){
   int k=99;
   for(unsigned v=m;v;v&=v-1)k=min(k,int(s[__builtin_ctz(v)]));
   int j=index[m];assert(j>=0);
   if(k-1+f(id,j)>=e)return true;
   m=_mm_movemask_epi8((__m128i)(s>rep(k)))&2047;
  }
  return false;
 }
 V update(V s,int x,int attained)const{
  return attained?hi(s,bmvec[x]&rep(attained+1)):s;
 }
 // If this returns true, EVERY ordering of id with first type z
 // and last type b forces the target. False is not an avoiding word.
 bool win(int id,int k,int z,int b,V l,V r){
  if((++calls&1023)==0&&(Clock::now()>=end||calls>=cap))throw Budget{};
  if(l[z]>=e||r[b]>=e)return true;
  if(k==1)return false;
  int az=l[z],br=r[b],aa=az,bb=br;
  if(blue(z,b)){
   if(br)aa=max(aa,br+1);
   if(az)bb=max(bb,az+1);
  }
  if(aa>=e||bb>=e)return true;
  if(k==2)return false;
  int il=id-st[z],ir=id-st[b],im=il-st[b];
  V rl=update(r,z,az), lr=update(l,b,br);
  V lm=update(l,b,bb), rm=update(r,z,aa);
  if(one(id,l)||one(id,r)||one(il,l)||one(il,rl)||one(ir,lr)||one(ir,r)||
     one(im,lm)||one(im,rm))return true;
  if(n-k>=horizon)return false;
  Key key{l,r,id,z,b};
  auto it=memo.find(key);if(it!=memo.end())return it->second;
  int R[11];fill(R,R+11,-1);
  bool ok=true;
  // Reveal the extreme types u,v of the middle. They can coincide as
  // vertices only if k=3. For each pair, it suffices to win by
  // consuming z alone, b alone, or both (merging both consumption orders).
  for(int us=active[im];us&&ok;us&=us-1){
   int u=__builtin_ctz(us);
   if(win(il,k-1,u,b,l,rl))continue;
   for(int vs=k==3?(1<<u):active[im-st[u]];vs;vs&=vs-1){
    int v=__builtin_ctz(vs);
    if(R[v]<0)R[v]=win(ir,k-1,z,v,lr,r);
    if(!R[v]&&!win(im,k-2,u,v,lm,rm)){ok=false;break;}
   }
  }
  if(memo.size()<270000)memo.emplace(key,ok);
  return ok;
 }
};
int longest(const vector<int>& a){
 int n=a.size(),best=1;
 for(int mask=1;mask<(1<<n);mask++){
  int i=0,j=n-1,m=mask,x=-1,t=0;
  while(m){
   int h;
   if(t%2){while(!(m>>j&1))--j;h=j--;}
   else{while(!(m>>i&1))++i;h=i++;}
   if(x>=0&&!blue(x,a[h]))break;
   x=a[h];++t;m^=1<<h;
  }
  best=max(best,t);
 }
 return best;
}
void validate(){
 W w={2,1,1,0,1,0,1,0,1,0,0};vector<int>a;
 for(int i=0;i<11;i++)for(int j=0;j<w[i];j++)a.push_back(i);
 int mins[11][11];for(auto &r:mins)fill(r,r+11,99);
 do{int &m=mins[a.front()][a.back()];m=min(m,longest(a));}
 while(next_permutation(a.begin(),a.end()));
 for(int e=3;e<=7;e++){
  Engine s(w,e);s.horizon=s.n;s.end=Clock::now()+chrono::seconds(30);s.cap=1000000000;
  for(int x=0;x<11;x++)for(int y=0;y<11;y++)if(mins[x][y]<99){
   bool g=s.win(s.sz-1,s.n,x,y,rep(1),rep(0));assert(!g||mins[x][y]>=e);
  }
 }
 puts("Validated forced-pair implications against exhaustive orders and subsets.");fflush(stdout);
}
int main(){
 validate();
 vector<W> A={{5,1,6,1,6,1,6,1,6,1,1},{5,6,1,1,6,1,6,1,6,1,1},
 {1,1,6,6,1,1,6,6,1,1,5},{8,7,1,1,8,7,1,1,7,1,1},
 {8,1,7,1,8,1,7,1,7,1,1},{7,2,7,1,7,1,7,2,7,1,1}};
 for(int j=0;j<6;j++){
  Engine s(A[j],j<3?15:18);s.end=Clock::now()+chrono::seconds(34);
  int proved[11]={},total=0,pairs=0,last=0;
  for(int x=0;x<11;x++)for(int y=0;y<11;y++)pairs+=A[j][x]>(x==y)&&A[j][y]>0;
  for(int h:{0,2,4,6,9,13,18,27,43}){
   if(Clock::now()>=s.end||total==pairs)break;
   s.memo.clear();s.horizon=h;last=h;
   for(int x=0;x<11&&Clock::now()<s.end;x++)for(int y=0;y<11&&Clock::now()<s.end;y++)
    if(A[j][x]>(x==y)&&A[j][y]&&!(proved[x]>>y&1)){
     s.cap=s.calls+(h<=4?40000:200000);
     try{
      if(s.win(s.sz-1,s.n,x,y,rep(1),rep(0))){proved[x]|=1<<y;++total;}
     }catch(Budget&){}
    }
  }
  printf("vector %d AP%d forced on %d/%d endpoint pairs, last horizon %d, calls %lld; masks by first type:",
    j+1,s.e,total,pairs,last,s.calls);
  for(int u:proved)printf(" %03X",u);puts("");fflush(stdout);
 }
}
'''
with tempfile.TemporaryDirectory() as td:
    p=Path(td)
    (p/"s.cpp").write_text(src)
    subprocess.run([shutil.which("g++") or "clang++","-std=c++17","-O3","-march=native",
                    str(p/"s.cpp"),"-o",str(p/"s")],check=True)
    subprocess.run([str(p/"s")],check=True,timeout=277)
```
