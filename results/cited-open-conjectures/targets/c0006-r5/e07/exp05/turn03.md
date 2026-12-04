```python
import ctypes as C
import itertools, random, tempfile, subprocess, shutil, time
from pathlib import Path
from collections import Counter
import numpy as np

source = r'''
#include <algorithm>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstring>
using namespace std;
using U=uint64_t;
struct Engine {
 int col[52], from[52][52], lr[52][52];
 long long calls=0,nodes=0,skip=0;
 int limit;
 bool stop=false;
 int sol[50];
 static bool blue(int x,int y){int d=abs(x-y);return d<=3||d>=8;}
 // Return a bit mask of positions in a witnessed left-starting AP.
 U witness(const int *w,int n,int ell){
  ++calls;
  memset(col,0,sizeof col);
  int ci[52]={};
  for(int i=n-2;i>=0;i--){
   int row=0,rj=-1;
   for(int j=i+1;j<n;j++)if(blue(w[i],w[j])){
    int l=max(2,col[j]+1),r=max(2,row+1);
    from[i][j]=ci[j];lr[i][j]=rj;
    if(l>=ell){
     int a=i,b=j;U bm=(1ull<<a)|(1ull<<b);
     for(int t=2;t<ell;t++){
      if(t%2==0){a=from[a][b];bm|=1ull<<a;}
      else {b=lr[a][b];bm|=1ull<<b;}
     }
     return bm;
    }
    if(l>row){row=l;rj=j;}
    if(r>col[j]){col[j]=r;ci[j]=i;}
   }
  }
  return 0;
 }
 // Compute every legal gap. If a witness uses the inserted vertex,
 // moving it past unselected positions keeps that same witness.
 U domains(const int *w,int n,int x){
  int v[52];U legal=0;
  for(int g=0;g<=n;){
   copy(w,w+g,v);v[g]=x;copy(w+g,w+n,v+g+1);
   U m=witness(v,n+1,20);
   if(!m){
    legal|=1ull<<g++;
    // Consecutive equal types give identical inserted words.
    while(g<=n&&w[g-1]==x)legal|=1ull<<g++;
   } else{
    assert(m&(1ull<<g));
    U h=m & (~0ull<<(g+1));
    int next=h?__builtin_ctzll(h):n+1;
    skip+=next-g-1;g=next;
   }
  }
  return legal;
 }
 bool solve(int *w,int n,int *rem){
  if(n==48){copy(w,w+n,sol);return true;}
  if(++nodes>limit){stop=true;return false;}
  int best=-1,sz=100;U mask=0;
  for(int x:{1,7,10,5,3,9})if(rem[x]){
   U m=domains(w,n,x);
   if(!m)return false;
   int size=__builtin_popcountll(m);
   if(size<sz){mask=m;sz=size;best=x;}
  }
  --rem[best];
  while(mask&&!stop){
   int g=__builtin_ctzll(mask);mask&=mask-1;
   if(g&&w[g-1]==best)continue;
   int v[52];copy(w,w+g,v);v[g]=best;copy(w+g,w+n,v+g+1);
   if(solve(v,n+1,rem))return true;
  }
  ++rem[best];return false;
 }
};
extern "C" int check(const int *w,int lim,int *sol,long long *stats){
 Engine e;e.limit=lim;
 if(e.witness(w,40,20))return -2;
 int rem[]={0,2,0,1,0,1,0,2,0,1,1},v[52];copy(w,w+40,v);
 int r=e.solve(v,40,rem)?1:e.stop?-1:0;
 if(r==1)copy(e.sol,e.sol+48,sol);
 stats[0]=e.nodes;stats[1]=e.calls;stats[2]=e.skip;return r;
}
'''
seed = tuple(2*int(c) for c in "001010114414442423232323")
runs = [(d,len(tuple(g))) for d,g in itertools.groupby(seed)]
def comps(s,k):
    if k==1:
        yield (s,)
    else:
        for i in range(s+1):
            for tail in comps(s-i,k-1):
                yield (i,)+tail
ds = (0,2,4,6,8)
choices = {d:list(comps(8-seed.count(d),sum(x==d for x,m in runs))) for d in ds}
def expand(index):
    a={}
    for d in ds:
        index,r=divmod(index,len(choices[d]))
        a[d]=iter(choices[d][r])
    return [d for d,m in runs for _ in range(m+next(a[d]))]

def count(w,ell):
    b=np.triu([[abs(x-y)<=3 or abs(x-y)>=8 for y in w] for x in w],1)
    L=R=b.astype(np.int64)
    for k in range(3,ell+1):
        L,R=b*(R[::-1].cumsum(0)[::-1]-R),b*(L.cumsum(1)-L)
    return int(L.sum())

with tempfile.TemporaryDirectory() as td:
    p=Path(td);(p/"s.cpp").write_text(source)
    subprocess.run([shutil.which("g++") or "clang++","-std=c++17","-O3","-shared","-fPIC",
                    str(p/"s.cpp"),"-o",str(p/"s.so")],check=True)
    lib=C.CDLL(str(p/"s.so"))
    P=C.POINTER(C.c_int)
    lib.check.argtypes=[P,C.c_int,P,C.POINTER(C.c_longlong)]
    arr=C.c_int*40; out=(C.c_int*48)();stats=(C.c_longlong*3)()
    rng=random.Random(41320)
    start=time.monotonic(); hist=Counter();tot=[0]*3
    # A fixed random permutation of the projection indices via a coprime stride.
    import math
    n=math.prod(map(len,choices.values()))
    off=rng.randrange(n);step=rng.randrange(1,n)
    while math.gcd(step,n)!=1:step=rng.randrange(1,n)
    print("index order offset/stride",off,step,flush=True)
    for t in range(n):
        if time.monotonic()-start>248:break
        j=(off+t*step)%n; w=expand(j)
        ans=lib.check(arr(*w),2400,out,stats)
        if t<100:assert (ans==-2)==(count(w,20)>0)
        hist[ans]+=1
        if ans!=-2:
            for k in range(3):tot[k]+=stats[k]
        if ans==1:
            v=list(out)
            assert all(v.count(d)==8 for d in ds)
            paths=count(v,20)
            tri=sum(all(4<=abs(v[i]-v[j])<=7 for i,j in itertools.combinations(S,2))
                    for S in itertools.combinations(range(48),3))
            assert paths==tri==0
            print("COUNTEREXAMPLE",v,"blue AP20",paths,"red MC3",tri,flush=True)
            break
        if (t+1)%10000==0:print("examined",t+1,sorted(hist.items()),flush=True)
    print("heavy AP / excluded all insertions / budget-limited / success",
          [hist[z] for z in (-2,0,-1,1)],
          "insertion nodes, witness calls, skipped gaps",tot,flush=True)
```
