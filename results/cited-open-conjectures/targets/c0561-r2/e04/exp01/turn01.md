```python
import itertools, os, shutil, subprocess, tempfile
from pathlib import Path

# Solve both 128-bit models by splitting the membership bits into two
# 64-bit antichains F,G at coordinate 7, outside the normalized triple.
# With w=(105,90,70,42,0), write E(F)=sum (w[k]+w[k+1])*h[k]-210|F|.
# A probe avoiding 7 is shattered at least if either slice shatters it;
# a probe containing 7 is shattered iff both slices shatter its remainder.
# Thus 2D >= E(F)+E(G)+sum (w[k]-w[k+1])*|Sh_k(F) XOR Sh_k(G)|.
# A negative pair has a negative-E slice, which we can put in standard
# S6-orbit position. Both vertical orientations are tested, not assumed.
src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <unordered_set>
#include <vector>
using namespace std;
using U=uint64_t;
using I=long long;
int pc(U x){return __builtin_popcountll(x);}
int idx(U x){return __builtin_ctzll(x);}
U bit(int i){return U(1)<<i;}
U lay[7],up[64],dn[64],cell[64][64],lut[720][8][256];
int w[]={105,90,70,42,0},gammaw[]={15,20,28,42};
void init(){
  for(int x=0;x<64;x++){
    lay[pc(x)]|=bit(x);
    for(int y=0;y<64;y++){
      if((x&y)==x){up[x]|=bit(y);dn[y]|=bit(x);}
      cell[x][x&y]|=bit(y);
    }
  }
  array<int,6> p={0,1,2,3,4,5}; int j=0;
  do{
    for(int x=0;x<64;x++){
      int y=0;for(int a=0;a<6;a++)if(x>>a&1)y|=1<<p[a];
      lut[j][x/8][1<<(x%8)]=bit(y);
    }
    for(int b=0;b<8;b++)for(int x=1;x<256;x++)
      if(x&(x-1))lut[j][b][x]=lut[j][b][x&(x-1)]|lut[j][b][x&-x];
    j++;
  }while(next_permutation(p.begin(),p.end()));
  assert(j==720);
}
U perm(U m,int j){
  U v=0;for(int b=0;b<8;b++,m>>=8)v|=lut[j][b][m&255];return v;
}
U sh(U m){
  U r=0;
  for(int s=0;s<64;s++)if(pc(s)<=3){
    int t=s;
    while((cell[s][t]&m)!=0){
      if(!t){r|=bit(s);break;} t=(t-1)&s;
    }
  }
  return r;
}
struct Info{
  U m,s,u=0,d=0; int n,e,h[4],r[7],nu[7],nd[7];
  Info(U a):m(a),s(sh(a)),n(pc(a)),e(-210*n){
    for(U z=a;z;z&=z-1){u|=up[idx(z)];d|=dn[idx(z)];}
    for(int k=0;k<4;k++){h[k]=pc(s&lay[k]);e+=(w[k]+w[k+1])*h[k];}
    for(int k=0;k<7;k++){
      r[k]=pc(m&lay[k]);nu[k]=pc(u&lay[k]);nd[k]=pc(d&lay[k]);
    }
  }
};
bool dir(const Info& f,const Info& g){
  for(int k=0;k<7;k++)
    if(f.nu[k]+g.r[k]>pc(lay[k]) || g.nd[k]+f.r[k]>pc(lay[k]))return false;
  return true;
}
pair<int,int> missing(U m,int c){
  for(int s=0;s<64;s++)if(pc(s)==3){
    if(c==0 && !(m&cell[s][0]))return {s,0};
    if(c==1)for(int z=s;z;z&=z-1)
      if(!(m&cell[s][z&-z]))return {s,z&-z};
  }
  return {-1,-1};
}
void root(U f,U g,int s,int t,int c,int D){
  vector<int> p;
  for(int a:{t,s^t,63^s})for(int z=a;z;z&=z-1)p.push_back(idx(z));
  printf("ROOT model=%d D=%d masks=",c,D);
  for(int x=0;x<128;x++)if((x<64?f:g)&bit(x%64)){
    int y=x&64;for(int i=0;i<6;i++)if(x>>p[i]&1)y|=1<<i;
    assert((y&7)!=c); printf(" %d",y);
  }
  puts("");
}
int main(){
  setbuf(stdout,nullptr);init();
  vector<U> cur{0};vector<Info> a;I labeled=1;
  while(!cur.empty()){
    unordered_set<U> seen;vector<U> next;
    for(U f:cur){
      a.emplace_back(f);
      for(U z=~(a.back().u|a.back().d);z;z&=z-1){
        U g=f|bit(idx(z)); if(seen.count(g))continue;
        next.push_back(g);for(int j=0;j<720;j++)seen.insert(perm(g,j));
      }
    }
    labeled+=seen.size();cur.swap(next);
  }
  vector<int> neg;int emin=0;
  for(int i=0;i<(int)a.size();i++)if(a[i].e<0){
    neg.push_back(i);emin=min(emin,a[i].e);
  }
  printf("six-bit labeled=%lld orbits=%zu E_negative_orbits=%zu min_E=%d\n",
         labeled,a.size(),neg.size(),emin);
  assert(labeled==7828354 && a.size()==16353);
  I shapes=0,placements=0,compatible=0,survive=0,exact[2]={},hits[2]={};
  for(int j=0;j<(int)a.size();j++){
    const Info& g=a[j];vector<pair<U,U>> orbit;
    for(int i:neg){
      if(g.e<0 && j<i)continue; // the sign of the vertical orientation is still tested
      const Info& f=a[i];int b=f.e+g.e;
      for(int k=0;k<4;k++)b+=gammaw[k]*abs(f.h[k]-g.h[k]);
      if(b>=0)continue;
      bool fg=dir(f,g),gf=dir(g,f);if(!fg&&!gf)continue;
      shapes++;
      if(orbit.empty()){
        for(int p=0;p<720;p++)orbit.emplace_back(perm(g.m,p),perm(g.s,p));
        sort(orbit.begin(),orbit.end());
        orbit.erase(unique(orbit.begin(),orbit.end()),orbit.end());
      }
      placements+=orbit.size();
      for(auto [m,s]:orbit){
        bool bottom=fg && !(f.u&m);
        if(!bottom && !(gf && !(f.d&m)))continue;
        compatible++;
        U diff=f.s^s;b=f.e+g.e;
        for(int k=0;k<4;k++)b+=gammaw[k]*pc(diff&lay[k]);
        if(b>=0)continue;
        survive++;
        U both=f.s&s, members=f.m|m;
        auto t0=missing(members,0),t1=missing(members,1);
        if(t0.first<0 && t1.first<0)continue;
        U united=sh(members);int D=-105*(f.n+g.n);
        for(int k=0;k<4;k++)
          D+=w[k]*(pc(united&lay[k])+(k?pc(both&lay[k-1]):0));
        assert(2*D>=b);
        for(int c=0;c<2;c++){
          auto [q,t]=c?t1:t0;if(q<0)continue;
          exact[c]++;
          if(D<0 && ++hits[c]==1)
            root(bottom?f.m:m,bottom?m:f.m,q,t,c,D);
        }
      }
    }
    if(hits[0]&&hits[1])break;
    if(j && j%4000==0)printf("processed %d/%zu\n",j,a.size());
  }
  printf("shape_pairs=%lld placements=%lld compatible=%lld lower_bound_negative=%lld\n",
         shapes,placements,compatible,survive);
  for(int c=0;c<2;c++)
    printf("model %d exact_defect_evaluations=%lld negative=%lld\n",c,exact[c],hits[c]);
}
'''
with tempfile.TemporaryDirectory() as td:
    source, exe = Path(td)/"fiber.cpp", Path(td)/"fiber"
    source.write_text(src)
    cc = shutil.which("g++") or shutil.which("clang++")
    if not cc:
        print("No C++ compiler available for the orbit enumeration.")
    else:
        subprocess.run([cc,"-std=c++17","-O3","-march=native",str(source),"-o",str(exe)],check=True)
        try:
            subprocess.run([str(exe)],check=True,timeout=265)
        except subprocess.TimeoutExpired:
            print("TIMEOUT: no exclusion from unfinished search.")
```
