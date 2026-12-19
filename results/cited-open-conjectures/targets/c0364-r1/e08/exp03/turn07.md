```python
import ctypes
import functools
import itertools as it
import math
import shutil
import subprocess
import tempfile
import time
from collections import Counter
from fractions import Fraction
from pathlib import Path

import numpy as np
from scipy.optimize import linprog

# Audit the unbounded detached-bottom exclusion in two independent pieces:
# (1) exhibit actual two-tableau seeds instead of assuming a dimension bound;
# (2) certify impossible corner equalities with exact rational Farkas sums.
start = time.monotonic()
src = r'''
#include <algorithm>
using namespace std;
struct T {
 int n,a[8]{},b[16]{},g[8]{},u[9][8]{},s[8][8]{},ans=0;
 void row(int i);
 void fill(int i,int j,int w,int*l,int*h,int*ls,int*hs){
  if(j>i){row(i+1);return;}
  int rem=g[i]-a[i]-w,L=max(l[j],rem-hs[j+1]),H=min(h[j],rem-ls[j+1]);
  if(i)H=min(H,a[i-1]-a[i]+(j?s[i-1][j-1]:0)-w);
  for(int z=L;z<=H&&ans<2;z++){
   u[i+1][j]=u[i][j]+z;s[i][j]=w+z;fill(i,j+1,w+z,l,h,ls,hs);
  }
 }
};
void T::row(int i){
 if(i==n){ans++;return;}
 int l[8]{},h[8]{},ls[9]{},hs[9]{};
 for(int j=i;j>=0;j--){
  l[j]=max(0,b[j+n-1-i]-u[i][j]);h[j]=b[j]-u[i][j];
  if(j)h[j]=min(h[j],u[i][j-1]-u[i][j]);
  if(l[j]>h[j])return;
  ls[j]=l[j]+ls[j+1];hs[j]=h[j]+hs[j+1];
 }
 int w=g[i]-a[i];if(ls[0]<=w&&w<=hs[0])fill(i,0,0,l,h,ls,hs);
}
extern "C" int count(int n,const int*a,const int*b,const int*g){
 T t{};t.n=n;int bal=0;
 for(int i=0;i<n;i++){
  if(g[i]<a[i]||g[i]-a[i]>b[0])return 0;
  t.a[i]=a[i];t.b[i]=b[i];t.g[i]=g[i];bal+=g[i]-a[i]-b[i];
 }
 if(!bal)t.row(0);return t.ans;
}
'''
with tempfile.TemporaryDirectory(prefix="lr_face_audit_") as tmp:
    path=Path(tmp)
    (path/"count.cpp").write_text(src)
    subprocess.run([shutil.which("c++") or "g++","-O3","-shared","-fPIC",
                    str(path/"count.cpp"),"-o",str(path/"count.so")],check=True)
    lib=ctypes.CDLL(str(path/"count.so"))
fn=lib.count
fn.argtypes=[ctypes.c_int]+[ctypes.POINTER(ctypes.c_int)]*3
fn.restype=ctypes.c_int
@functools.lru_cache(maxsize=60000)
def arr(x):return (ctypes.c_int*len(x))(*x)
def lr(a,b,g):return fn(len(a),arr(a),arr(b),arr(g))
def shape(d):return tuple(sum(d[j:]) for j in range(len(d)+1))
def cost(m):
    a=shape(tuple(m>>i&1 for i in range(6)))
    return sum(v*(v-1)//2 for v in Counter(a).values())
def submask(s,m):return s&m==s
def subs(m):
    s=m
    while True:
        yield s
        if not s:break
        s=(s-1)&m

# Only inclusion-minimal allowed support pairs need certificates.
minimal=[]
for a,g in it.product(range(64),repeat=2):
    if cost(a)+cost(g)>9:continue
    if any(cost(a^(1<<j))+cost(g)<=9 for j in range(6) if a>>j&1):continue
    if any(cost(g^(1<<j))+cost(a)<=9 for j in range(6) if g>>j&1):continue
    minimal.append(a|(g<<6))
print("minimal gap-support pairs for cost(alpha)+cost(gamma)<=9:",len(minimal),flush=True)

@functools.lru_cache(None)
def parts(mask,cap,binary):
    out=[]
    for vals in it.product(range(1,cap+1) if not binary else (1,),repeat=mask.bit_count()):
        itv=iter(vals)
        x=shape(tuple(next(itv) if mask>>j&1 else 0 for j in range(6)))
        out.append((x,sum(x)))
    return out

# Parent mu-e_i always admits the indicated positive gap positions,
# even when the decreased part coalesces with the next block.
for i,mp in [(2,0b101001),(4,0b100110),(6,0b011010)]:
    unresolved=set(minimal)
    seeds=[]
    for bound in (1,2,3):
        for target in sorted(unresolved.copy()):
            if target not in unresolved:continue
            if time.monotonic()-start>96:break
            def find():
                masks=sorted(((am,gm,bm) for am in subs(target&63)
                              for gm in subs(target>>6) for bm in subs(mp) if am and gm and bm),
                             key=lambda t:sum(m.bit_count() for m in t))
                for am,gm,bm in masks:
                    for b,sb in parts(bm,bound,False):
                        for a,sa in parts(am,bound,False):
                            for g0,sg in parts(gm,bound,False):
                                d=sa+sb-sg
                                if d<0 or d%7:continue
                                g=tuple(x+d//7 for x in g0)
                                if lr(a,b,g)==2:return am|(gm<<6),a,b,g
                return None
            ex=find()
            if ex:
                s,*_=ex;seeds.append(ex)
                unresolved={t for t in unresolved if not submask(s,t)}
        if not unresolved:break
    print("corner",i,"two-hive seeds",len(seeds),"uncovered minimal supports",len(unresolved),
          "example",seeds[:1],"first uncovered",sorted(unresolved)[:4],flush=True)

# x = six alpha gaps, six gamma gaps, and (p-q,q-r,r).
# Eliminate gamma_7 by trace. For a rank-h Horn form, 7*slack =
# row*x+h. All rational certificates below are rechecked with integers.
eye=np.eye(15,dtype=np.int64)
zero=eye[0]*0
def tails(rows):return [sum(rows[j:],zero.copy()) for j in range(len(rows)+1)]
a=tails(list(eye[:6]));g=tails(list(eye[6:12]))
p,q,r,_=tails(list(eye[12:]))
b=[p,p,q,q,r,r,zero]
trace=sum(a+b,zero.copy())-sum(g,zero.copy())
rows=[]; rhs=[]; labels=[]; singleton={}
for h in range(1,7):
    subs_h=list(it.combinations(range(7),h))
    sh={s:tuple(s[j]-j for j in reversed(range(h))) for s in subs_h}
    bysize={}
    for s in subs_h:bysize.setdefault(sum(sh[s]),[]).append(s)
    for I,J in it.product(subs_h,repeat=2):
        for K in bysize.get(sum(sh[I])+sum(sh[J]),[]):
            if lr(sh[I],sh[J],sh[K])!=1:continue
            R=7*(sum((a[u] for u in I),zero.copy())+
                 sum((b[u] for u in J),zero.copy())-
                 sum((g[u] for u in K),zero.copy()))-h*trace
            if h==1:singleton[I[0],J[0]]=len(rows)
            rows.append(R);rhs.append(7*(1 if h==1 else 2)-h);labels.append((I,J,K))
assert len(rows)==2042
baseN=len(rows)
rows+=list(eye);rhs += [0]*12+[1]*3
labels += [("gap",j) for j in range(15)]
A0=np.array(rows);B0=np.array(rhs)
hist=Counter()
largest=0
first=True
for U in it.product(range(6),range(4),range(2)):
    if time.monotonic()-start>249:break
    ids=[singleton[u,j] for u,j in zip(U,(1,3,5))]
    A=np.vstack([A0,-A0[ids]])
    base=np.r_[B0,-B0[ids]]
    names=labels+[("tight",u,j) for u,j in zip(U,(1,3,5))]
    remaining=set(minimal)
    cache=set(range(baseN,baseN+18))
    def prove(t):
        B=base.copy()
        for j in range(12):B[baseN+j]=t>>j&1
        for small in (True,False):
            which=np.array(sorted(cache) if small else range(len(B)),dtype=int)
            eqs=np.vstack((A[which].T,B[which]))
            sol=linprog(np.ones(len(which)),A_eq=eqs,b_eq=[0]*15+[1],
                        bounds=(0,None),method="highs-ds")
            if not sol.success:continue
            coeff={int(k):Fraction(float(y)).limit_denominator(10**7)
                   for k,y in zip(which,sol.x) if y>1e-10}
            den=math.lcm(*(v.denominator for v in coeff.values()))
            z={k:int(v*den) for k,v in coeff.items()}
            assert min(z.values())>0
            assert all(sum(c*int(A[k,j]) for k,c in z.items())==0 for j in range(15))
            assert sum(c*int(B[k]) for k,c in z.items())>0
            cache.update(z)
            return z
        return None
    # Try the relaxation without any support-cost bound first.
    z=prove(0)
    if z:
        hist["tuples excluded without cost bound"]+=1
        if first:
            print("Farkas example (zero-based)",U,[(names[k],c) for k,c in z.items()],
                  "rhs",sum(c*int(base[k]) for k,c in z.items()),flush=True)
            first=False
        remaining.clear();largest=max(largest,len(z))
    while remaining and time.monotonic()-start<249:
        t=min(remaining);z=prove(t)
        if z is None:
            hist["not excluded by real relaxation"]+=1;remaining.remove(t);continue
        largest=max(largest,len(z));hist["support-dependent certificates"]+=1
        basic=sum(c*int(base[k]) for k,c in z.items())
        affected=[(k-baseN,c) for k,c in z.items() if baseN<=k<baseN+12]
        remaining={s for s in remaining if basic+sum(c*((s>>j)&1) for j,c in affected)<=0}
    if not remaining:hist["finished tuples"]+=1
print("exact Farkas audit:",dict(hist),"largest certificate support",largest,flush=True)
```
