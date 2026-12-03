```python
from itertools import product
from math import comb
from pathlib import Path
from tempfile import TemporaryDirectory
from subprocess import run
from shutil import which

# An anchor on an off-p secant with six reds can be put on the line
# at infinity. There are six distinct marked slopes, two finite reds,
# p, and ten finite blues. Every finite blue is on the horizontal
# through exactly one of the three finite owners (the anchor is the
# horizontal direction).
#
# Two populated horizontal rows cannot suffice: if they have x,y blues,
# the cross-pairs form an x-by-y grid covered by at most seven nonaxis
# lines in the grid coordinates. The two support owners cannot cover a
# cross-pair. After sending the supports to the coordinate axes in the
# dual, each other owner gives a line of nonzero finite slope.
# The degree-7 product vanishes on the grid, so its leading coefficients
# of X^i Y^(7-i) vanish whenever i<x and 7-i<y (divide by the two
# monic grid polynomials). For x+y=10 and max(x,y)<=7 these include
# two adjacent coefficients. This is impossible for a real-rooted
# product with all roots nonzero, by Rolle, including multiplicities.
# If max(x,y)>7 just count intersections along one grid axis.
# One populated row is ruled out directly by red unsafety.
for x in range(1,10):
    y=10-x
    if max(x,y)<=7:
        missing=[i for i in range(8) if i<x and 7-i<y]
        assert any(i+1 in missing for i in missing)
print("two-row obstruction verified for all nine nonempty splits",flush=True)

# Sweep the finite points by x-t*y, where increasing t crosses the
# six marked directions in order. Equal projection reverses a consecutive
# block, with strictly increasing initial row labels. At a marked slope
# several DISJOINT reversals must be allowed simultaneously. This is a
# necessary test for the full real realization space, not a sample.
src=r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <unordered_set>
#include <vector>
using namespace std;
using U=uint64_t;
struct Move { int a,n; unsigned reds,blues,p,bmask; U flip; };
struct State { U ord; unsigned meta;
 bool operator==(const State&o)const{return ord==o.ord&&meta==o.meta;}
};
struct Hash { size_t operator()(const State&s)const{
 U x=s.ord^(U(s.meta)*0x9e3779b97f4a7c15ULL);
 x^=x>>30;x*=0xbf58476d1ce4e5b9ULL;x^=x>>27;return x^(x>>31);
}};
array<int,13> row,clr,blbit;
unordered_set<State,Hash> seen;
U target;
int cap,exactone;
long long visits=0;
bool limitHit;
vector<U> path,ans;
int digit(U v,int j){return (v>>(4*j))&15;}
U swapbits(U v,int i,int j){U d=digit(v,i)^digit(v,j);return (d<<(4*i))|(d<<(4*j));}
bool dfs(U ord,int marked,unsigned safe){
 if(ord==target){
   if(marked==6 && safe==1023){ans=path;return true;}
   return false;
 }
 State state{ord,(safe<<3)|unsigned(marked)};
 if(seen.count(state))return false;
 if(int(seen.size())>=cap){limitHit=true;return false;}
 seen.insert(state);++visits;
 Move mv[30];int nm=0;
 for(int i=0;i<12;i++){
   unsigned r=0,b=0,p=0,bb=0;
   for(int j=i;j<13 && j<i+3;j++){
     int id=digit(ord,j);
     if(j>i && row[id]<=row[digit(ord,j-1)])break;
     if(clr[id]==0){b++;bb|=blbit[id];}else if(clr[id]==1)r++;else p++;
     if(j>i)mv[nm++]={i,j-i+1,r,b,p,bb,swapbits(ord,i,j)};
   }
 }
 // At a marked slope both finite reds must meet p or exactly one
 // blue, and some blue-only crossing must witness this infinity red.
 // A mixed group with one blue makes that blue unsafe.
 if(marked<6){
   auto choose=[&](auto&&self,int idx,int last,U flip,int hit,int witness,unsigned own)->bool{
     if(hit==2 && witness){
       if(!exactone || !(safe&own)){
         path.push_back((U(1)<<62)|(U(marked+1)<<54)|(ord^flip));
         if(dfs(ord^flip,marked+1,safe|own))return true;
         path.pop_back();
       }
       // Additional disjoint blue-only crossings at the same slope CAN
       // matter, so do not stop the search after testing this subset.
     }
     for(int k=idx;k<nm;k++){
       auto m=mv[k];if(m.a<last)continue;
       if(m.p && m.blues)continue;
       if(m.reds && !m.p && m.blues!=1)continue;
       if(!m.reds && m.blues<2)continue;
       unsigned extra=m.reds&&m.blues?m.bmask:0;
       if(exactone&&(extra&safe))continue;
       if(self(self,k+1,m.a+m.n,flip^m.flip,hit+m.reds,
               witness||(!m.p&&!m.reds&&m.blues>=2),own|extra))return true;
       if(limitHit)return false;
     }
     return false;
   };
   if(choose(choose,0,0,0,0,0,0))return true;
 }
 // At an unmarked slope: p cannot mix colors; else both colors must
 // occur, with one a singleton. Disjoint tied blocks can be serialized.
 for(int k=0;k<nm;k++){
   auto m=mv[k];
   if(m.p ? (m.reds&&m.blues) : (!m.reds||!m.blues||(m.reds>1&&m.blues>1)))continue;
   unsigned own=(!m.p&&m.reds>=2)?m.bmask:0;
   if(exactone&&(safe&own))continue;
   path.push_back(ord^m.flip);
   if(dfs(ord^m.flip,marked,safe|own))return true;
   path.pop_back();if(limitHit)return false;
 }
 return false;
}
int main(int argc,char**argv){
 cap=atoi(argv[1]);exactone=atoi(argv[2]);
 long long counts[3]={};int total=0;int sample=0;
 auto start=chrono::steady_clock::now();
 for(int x=1;x<=8;x++)for(int y=1;x+y<10;y++){
   int z=10-x-y,n[3]={x,y,z};
   for(int pr=0;pr<3;pr++)
   for(int i=0;i<=x;i++)for(int j=0;j<=y;j++)for(int k=0;k<=z;k++){
     array<int,7> t={x,y,z,pr,i,j,k};
     // Reverse vertical order and/or horizontal order globally.
     array<int,7> v={z,y,x,2-pr,k,j,i},h={x,y,z,pr,x-i,y-j,z-k},
                  vh={z,y,x,2-pr,z-k,y-j,x-i};
     if(t>v||t>h||t>vh)continue;
     int pos[3]={i,j,k},id=0,bc=0;U initial=0;target=0;
     for(int q=0;q<3;q++)for(int a=0;a<=n[q];a++,id++){
       row[id]=q;clr[id]=(a==pos[q])?(q==pr?2:1):0;
       blbit[id]=clr[id]==0?(1<<bc++):0;
       initial|=U(id)<<(4*id);
     }
     int out=0;
     for(int q=2;q>=0;q--)for(int a=0;a<13;a++)if(row[a]==q)target|=U(a)<<(4*out++);
     seen.clear();path.clear();ans.clear();limitHit=false;
     bool sat=dfs(initial,0,0);
     int res=sat?1:limitHit?2:0;counts[res]++;total++;
     if(res && sample++<6)
       printf("non-excluded row counts=%d,%d,%d p-row=%d owner positions=%d,%d,%d result=%s nodes=%zu\n",
               x,y,z,pr,i,j,k,sat?"allowable sweep":"budget",seen.size());
     if(total%500==0){
       printf("orbits %d excluded %lld allowable %lld budget %lld nodes %lld\n",
              total,counts[0],counts[1],counts[2],visits);fflush(stdout);
     }
     if(chrono::duration<double>(chrono::steady_clock::now()-start).count()>215)goto done;
   }
 }
 done:printf("FINAL exactone=%d orbits %d excluded %lld allowable %lld budget %lld nodes %lld\n",
             exactone,total,counts[0],counts[1],counts[2],visits);
}
'''
def patterns():
    for x in range(1,9):
        for y in range(1,10-x):
            z=10-x-y
            for p,i,j,k in product(range(3),range(x+1),range(y+1),range(z+1)):
                t=(x,y,z,p,i,j,k)
                if t==min(t,(z,y,x,2-p,k,j,i),(x,y,z,p,x-i,y-j,z-k),
                          (z,y,x,2-p,z-k,y-j,x-i)):
                    yield t
print("total three-row orbits",sum(1 for _ in patterns()),flush=True)
cc=which("c++") or which("g++") or which("clang++")
assert cc
with TemporaryDirectory() as d:
    f=Path(d)/"sweep.cpp"; e=Path(d)/"sweep"; f.write_text(src)
    run([cc,"-std=c++17","-O3",str(f),"-o",str(e)],check=True)
    run([str(e),"75000","0"],check=True)
```
