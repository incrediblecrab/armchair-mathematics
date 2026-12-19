```python
import shutil, subprocess, tempfile
from pathlib import Path

# Independent check of both models, without assuming any missing trace.
# Enumerate labeled six-point antichains by increasing member mask, not
# orbit augmentation. Use only 2D >= E(F)+E(G) to shortlist slice pairs.
# Then count traces directly on the 128-member family for all 64 probes
# of size <=3. No rank-capacity or shattered-set-distance cuts are used.
src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <set>
#include <vector>
using namespace std;
using U=uint64_t;
using L=long long;
U bit(int x){return U(1)<<x;}
int pc(U x){return __builtin_popcountll(x);}
int idx(U x){return __builtin_ctzll(x);}
U up[64],downward[64];
vector<array<int,64>> perms;
vector<array<U,8>> six[4];
struct Cell { U lo=0,hi=0; };
struct Probe { int k; vector<Cell> cells; };
vector<Probe> seven;
const int w[4]={105,90,70,42}, v[4]={195,160,112,42};

void init(){
  for(int x=0;x<64;x++)for(int y=0;y<64;y++)
    if((x&y)==x){up[x]|=bit(y);downward[y]|=bit(x);}
  array<int,6> p={0,1,2,3,4,5};
  do {
    array<int,64> a{};
    for(int x=0;x<64;x++)for(int i=0;i<6;i++)if(x&(1<<i))a[x]|=1<<p[i];
    perms.push_back(a);
  } while(next_permutation(p.begin(),p.end()));
  for(int s=0;s<128;s++)if(pc(s)<=3){
    Probe q{pc(s),{}}; array<U,8> row{}; int j=0;
    for(int t=s;;t=(t-1)&s){
      Cell c;
      for(int x=0;x<128;x++)if((x&s)==t){
        if(x<64)c.lo|=bit(x);else c.hi|=bit(x-64);
      }
      q.cells.push_back(c);row[j++]=c.lo;
      if(t==0)break;
    }
    seven.push_back(q);
    if(s<64)six[pc(s)].push_back(row);
  }
  assert(seven.size()==64);
}
template<int k> int hk(U m){
  int h=0;
  for(const auto& row:six[k]){
    bool ok=true;
    for(int j=0;j<(1<<k);j++)if(!(m&row[j])){ok=false;break;}
    h+=ok;
  }
  return h;
}
struct Item {U m; int e,n;};
vector<Item> pool,roots;
set<U> negative_orbits_seen;
L labeled=0,negative_labeled=0;
int emin=0;
void enumerate6(U m,U candidates,int n){
  labeled++;
  int e=v[0]*int(m!=0)+v[1]*hk<1>(m)+v[2]*hk<2>(m)+v[3]*hk<3>(m)-210*n;
  emin=min(emin,e);
  if(e<525)pool.push_back({m,e,n}); // threshold verified before use
  if(e<0){
    negative_labeled++;
    if(!negative_orbits_seen.count(m)){
      roots.push_back({m,e,n});
      for(const auto& p:perms){
        U image=0;
        for(U z=m;z;z&=z-1)image|=bit(p[idx(z)]);
        negative_orbits_seen.insert(image);
      }
    }
  }
  while(candidates){
    int x=idx(candidates);candidates&=candidates-1;
    enumerate6(m|bit(x),candidates&~(up[x]|downward[x]),n+1);
  }
}
int defect(U lo,U hi){
  int d=-105*(pc(lo)+pc(hi));
  for(const Probe& q:seven){
    bool shattered=true;
    for(Cell c:q.cells)
      if(!((c.lo&lo)|(c.hi&hi))){shattered=false;break;}
    if(shattered)d+=w[q.k];
  }
  return d;
}
int main(){
  setbuf(stdout,nullptr);init();enumerate6(0,~U(0),0);
  printf("labeled=%lld negative_E_labeled=%lld negative_E_orbits=%zu "
         "min_E=%d pool=%zu\n",labeled,negative_labeled,roots.size(),emin,pool.size());
  assert(labeled==7828354 && negative_labeled==(L)negative_orbits_seen.size());
  assert(emin>=-525);
  L exact=0,zero=0,hits=0;int least=100000,least_positive=100000;
  for(const Item& f:roots){
    U u=0,b=0;
    for(U z=f.m;z;z&=z-1){u|=up[idx(z)];b|=downward[idx(z)];}
    for(const Item& g:pool){
      if(f.e+g.e>=0)continue;
      bool lower=!(g.m&u),upper=!(g.m&b);
      if(!lower&&!upper)continue;
      // Flipping only bit 7 preserves every shattering indicator, so if
      // both orientations are Sperner, one direct trace count tests both.
      U lo=lower?f.m:g.m,hi=lower?g.m:f.m;
      int d=defect(lo,hi);exact++;
      assert(2*d>=f.e+g.e);
      least=min(least,d);
      if(d>0)least_positive=min(least_positive,d);
      if(d==0)zero++;
      if(d<0 && ++hits==1){
        printf("NEGATIVE D=%d masks=",d);
        for(int x=0;x<128;x++)if((x<64?lo:hi)&bit(x%64))printf(" %d",x);
        puts("");
      }
    }
  }
  printf("direct_pair_evaluations=%lld min_D=%d zero=%lld "
         "least_positive_among_evaluated=%d negative=%lld\n",
         exact,least,zero,least_positive,hits);
}
'''
with tempfile.TemporaryDirectory() as td:
    source, exe = Path(td)/"verify.cpp", Path(td)/"verify"
    source.write_text(src)
    cc = shutil.which("g++") or shutil.which("clang++")
    if cc:
        subprocess.run([cc, "-O3", "-march=native", "-std=c++17",
                        str(source), "-o", str(exe)], check=True)
        try:
            subprocess.run([str(exe)], timeout=275, check=True)
        except subprocess.TimeoutExpired:
            print("Independent check incomplete; timeout.")
    else:
        print("Independent check unavailable: no C++ compiler.")
```
