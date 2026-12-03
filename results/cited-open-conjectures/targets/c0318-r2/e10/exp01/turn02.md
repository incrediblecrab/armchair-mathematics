```python
from pathlib import Path
import ctypes as C
import shutil
import subprocess
import time
import numpy as np

out, = [p.parent for p in Path(".").glob("kalai15-*/universe.npz")]
print("artifacts", out, "compiler", shutil.which("c++"), flush=True)
src = r'''
#include <algorithm>
#include <cstdint>
#include <vector>
#include <numeric>
struct Mask {uint64_t l,h;};
static inline bool apart(Mask a, Mask b){return !(a.l&b.l) && !(a.h&b.h);}
static inline Mask join(Mask a, Mask b){return {a.l|b.l,a.h|b.h};}
struct RNG {
 uint64_t s;
 uint32_t operator()(){s^=s>>12;s^=s<<25;s^=s>>27;return (s*2685821657736338717ULL)>>32;}
 int ix(int n){return (uint64_t((*this)())*n)>>32;}
};
extern "C" int pair2(const Mask* x,int* p,const int* q,int n,uint64_t seed){
 // On success, p[i] and q[i] are disjoint; exchanges preserve earlier pairs.
 RNG r{seed};
 for(int i=0;i<n;i++){
   bool ok=false;
   for(int a=0;a<128;a++){
     int j=i+r.ix(n-i);
     if(apart(x[q[i]],x[p[j]])){std::swap(p[i],p[j]);ok=true;break;}
   }
   if(!ok){
     for(int a=0;a<300000;a++){
       int j=r.ix(i),k=i+r.ix(n-i);
       if(i && apart(x[q[i]],x[p[j]]) && apart(x[q[j]],x[p[k]])){
         std::swap(p[j],p[k]);std::swap(p[i],p[k]);ok=true;break;
       }
     }
   }
   if(!ok)return i;
 }
 return n;
}
extern "C" int attach(const Mask* x,const int* piv,const int* mate,int n,
                       const int* extra,int m,int* slot,uint64_t seed){
 RNG r{seed};
 int blocks=(n+63)/64;
 std::vector<uint64_t> rows(blocks*90);
 std::vector<Mask> used(n);
 auto mark=[&](int j,Mask a){
   uint64_t b=uint64_t(1)<<(j%64);auto row=&rows[(j/64)*90];
   for(uint64_t u=a.l;u;u&=u-1)row[__builtin_ctzll(u)]|=b;
   for(uint64_t u=a.h;u;u&=u-1)row[64+__builtin_ctzll(u)]|=b;
 };
 for(int j=0;j<n;j++){
   Mask a=x[piv[j]];
   if(mate[j]>=0)a=join(a,x[mate[j]]);
   mark(j,a);used[j]=a;
 }
 int missed=0;
 for(int i=0;i<m;i++){
   Mask a=x[extra[i]];
   int j=-1;
   for(int z=0;z<80;z++){
     int k=r.ix(n);
     if(apart(a,used[k])){j=k;break;}
   }
   if(j<0){
     int c[12],nc=0;
     for(uint64_t u=a.l;u;u&=u-1)c[nc++]=__builtin_ctzll(u);
     for(uint64_t u=a.h;u;u&=u-1)c[nc++]=64+__builtin_ctzll(u);
     int h=r.ix(blocks);
     for(int z=0;z<blocks;z++){
       const auto row=&rows[h*90];
       uint64_t v=(h<blocks-1 || n%64==0)?~uint64_t(0):(uint64_t(1)<<(n%64))-1;
       for(int t=0;t<nc && v;t++)v&=~row[c[t]];
       if(v){j=64*h+__builtin_ctzll(v);break;}
       if(++h==blocks)h=0;
     }
   }
   if(j<0)missed++;
   else{mark(j,a);used[j]=join(used[j],a);}
   slot[i]=j;
 }
 return missed;
}
extern "C" int audit(const Mask* x,const int* piv,const int* mate,int n,
                     const int* extra,const int* slot,int m,int* margin){
 // Force an uncovered y. Count bins with no candidate meeting y, and
 // subtract ALL uncovered candidates meeting y (including y itself).
 std::vector<int> head(n,-1),next(m,-1),miss;
 for(int i=0;i<m;i++){
   if(slot[i]<0)miss.push_back(i);
   else{next[i]=head[slot[i]];head[slot[i]]=i;}
 }
 int bad=0;
 for(int i:miss){
   Mask y=x[extra[i]];
   int required=0;
   for(int k:miss)required+=!apart(y,x[extra[k]]);
   int empty=0;
   for(int j=0;j<n && empty<required;j++){
     if(!apart(y,x[piv[j]]) || (mate[j]>=0 && !apart(y,x[mate[j]])))continue;
     int k=head[j];while(k>=0 && apart(y,x[extra[k]]))k=next[k];
     empty+=k<0;
   }
   margin[i]=empty-required;
   bad+=empty<required;
 }
 return bad;
}
'''
(out/"pack2.cpp").write_text(src)
subprocess.run(["c++","-std=c++17","-O3","-shared","-fPIC",str(out/"pack2.cpp"),
                "-o",str(out/"pack2.so")],check=True)
helper = r'''
import ctypes as C
from pathlib import Path
import numpy as np
out, = [p.parent for p in Path(".").glob("kalai15-*/universe.npz")]
lib=C.CDLL(str((out/"pack2.so").resolve()))
vp=C.c_void_p
ii=C.c_int
uu=C.c_uint64
lib.pair2.argtypes=[vp,vp,vp,ii,uu]
lib.attach.argtypes=[vp,vp,vp,ii,vp,ii,vp,uu]
lib.audit.argtypes=[vp,vp,vp,ii,vp,vp,ii,vp]
def ptr(x):return x.ctypes.data
def ids(b):return np.flatnonzero(b).astype(np.int32)
z=np.load(out/"universe.npz")
x=z["masks"];st=z["starts"];ears=z["ears"]
ex=np.repeat(ears,np.diff(st))
earbits=x[:,0]&32767
pending=np.load(out/"cover.npz")["prospective_anchors"]
def meet(i):
    return ((x[:,0]&x[i,0])|(x[:,1]&x[i,1]))!=0
def skeleton(i):
    e=int(earbits[i]);p=e&-e;q=e^p
    assert q.bit_count()==1
    a=(earbits&p)!=0;b=(earbits&q)!=0
    both=ids(a&b);P=ids(a&~b);Q=ids(b&~a)
    seed=1234567+e
    rng=np.random.default_rng(seed)
    rng.shuffle(P)
    assert lib.pair2(ptr(x),ptr(P),ptr(Q),len(P),seed)==len(P)
    piv=np.r_[both,P];mate=np.r_[np.full(len(both),-1,np.int32),Q]
    shuffle=rng.permutation(len(piv))
    piv=piv[shuffle];mate=mate[shuffle]
    assert len(piv)==208012 and len(np.unique(piv))==len(piv)
    good=mate>=0;A=x[piv[good]];B=x[mate[good]]
    assert not np.any(A&B)
    return piv,mate
def pack(i,piv,mate,active,seed,order=0):
    extra=ids(meet(i)&active&((earbits&earbits[i])==0))
    rng=np.random.default_rng(seed)
    rng.shuffle(extra)
    if order!=1:
        key=ex[extra].astype(np.int16)
        if order==0:key=-key
        extra=extra[np.argsort(key,kind="stable")]
    slot=np.empty_like(extra)
    m=lib.attach(ptr(x),ptr(piv),ptr(mate),len(piv),ptr(extra),len(extra),ptr(slot),seed)
    assert m==np.count_nonzero(slot<0)
    # Check every bin's union independently, one layer at a time.
    U=x[piv].copy();g=mate>=0;U[g]|=x[mate[g]]
    h=np.flatnonzero(slot>=0);h=h[np.argsort(slot[h],kind="stable")]
    if len(h):
        s=slot[h];new=np.r_[True,s[1:]!=s[:-1]]
        depth=np.arange(len(h))-np.maximum.accumulate(np.where(new,np.arange(len(h)),0))
        for d in range(depth.max()+1):
            t=h[depth==d];B=x[extra[t]]
            assert not np.any(U[slot[t]]&B)
            U[slot[t]]|=B
    return extra,slot,m
'''
(out/"helper2.py").write_text(helper)
exec(helper)
act=np.ones(len(x),bool)
todo=pending[ears[pending]==2]
for o in todo[:4]:
    i=st[o]
    t=time.monotonic()
    piv,mate=skeleton(i)
    print("orbit",o,"ear bits",int(earbits[i]),"skeleton seconds",round(time.monotonic()-t,2),flush=True)
    t=time.monotonic()
    extra,slot,m=pack(i,piv,mate,act,8881+int(o))
    print("pool",int(meet(i).sum()),"outsiders",len(extra),"unassigned",m,
          "seconds",round(time.monotonic()-t,2),flush=True)
    if m<2500:
        margin=np.empty_like(slot)
        bad=lib.audit(ptr(x),ptr(piv),ptr(mate),len(piv),ptr(extra),ptr(slot),len(extra),ptr(margin))
        print("unresolved forced-outsider branches",bad,"of",m,flush=True)
        if bad==0:
            np.savez_compressed(out/f"anchor-{o}.npz",representative=i,pivots=piv,mates=mate,
                                extra=extra,slot=slot,denominator=1)
    if time.monotonic()-t>38:break
```
