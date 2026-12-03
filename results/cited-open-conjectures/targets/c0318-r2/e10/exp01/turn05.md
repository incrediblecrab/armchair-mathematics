```python
import ctypes as C
import hashlib
import subprocess
import tempfile
import time
from collections import defaultdict
from functools import lru_cache
from itertools import combinations
from pathlib import Path

import numpy as np

M = 208012
t0 = time.monotonic()
out = Path(tempfile.mkdtemp(prefix="kalai15-t5-", dir=".")).resolve()

def chord(i, j):
    d = (j-i) % 15
    if d > 7:
        i, d = j, 15-d
    assert 2 <= d <= 7
    return 1 << (15*(d-2)+i)

@lru_cache(None)
def triang(i, j):
    if j-i <= 2:
        return (0,)
    a = []
    for k in range(i+1, j):
        b = (chord(i,k) if k>i+1 else 0) | (chord(k,j) if j>k+1 else 0)
        a.extend(b|s|t for s in triang(i,k) for t in triang(k,j))
    return a

U = set(triang(0,14))
triang.cache_clear()
assert len(U) == 742900
top = sum(1 << (15*d+14) for d in range(6))
rf = [chord(-i%15,(-i-d)%15) for d in range(2,8) for i in range(15)]
def orbit(t):
    y, z = 0, t
    while z:
        b = z & -z
        y |= rf[b.bit_length()-1]
        z ^= b
    g = []
    for z in (t,y):
        for _ in range(15):
            g.append(z)
            z = ((z&~top)<<1) | ((z&top)>>14)
    return list(dict.fromkeys(g))

rep = []
while U:
    t = U.pop()
    g = orbit(t)
    U.difference_update(g)
    rep.append(min(g))
rep.sort(key=lambda t: ((t&32767).bit_count(),t))
X, st, orient = [], [0], []
classes = defaultdict(list)
for o,t in enumerate(rep):
    g = orbit(t)
    if (t&32767).bit_count() == 3:
        s = min(g,key=lambda z:(z&32767,z))
        classes[s&32767].append(o)
    else:
        s = t
    orient.append(s)
    X.extend(g)
    st.append(len(X))
st = np.asarray(st,dtype="<i4")
ne = np.array([(t&32767).bit_count() for t in rep],np.int8)
ee = np.repeat(ne,np.diff(st))
x = np.array([(t&((1<<64)-1),t>>64) for t in X],dtype="<u8")
ear = x[:,0]&32767
assert len(rep)==24834 and len(X)==742900 and sum(map(len,classes.values()))==4696
assert all(t.bit_count()==12 for t in X)
np.savez(out/"universe.npz",masks=x,starts=st,ears=ne)
print("canonical triple classes (ear mask, orbit count):",
      sorted((k,len(v)) for k,v in classes.items()),flush=True)

src = r'''
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <vector>
struct Mask {uint64_t l,h;};
static inline bool apart(Mask a,Mask b){return !(a.l&b.l) && !(a.h&b.h);}
static inline Mask join(Mask a,Mask b){return {a.l|b.l,a.h|b.h};}
struct R {
 uint64_t s;
 int ix(int n){assert(n>0);s^=s>>12;s^=s<<25;s^=s>>27;
 return ((uint64_t)((s*2685821657736338717ULL)>>32)*n)>>32;}
};
extern "C" int pairs(const Mask* x,int* p,const int* q,int n,uint64_t seed){
 R r{seed};
 for(int i=0;i<n;i++){
   bool ok=false;
   for(int a=0;a<128;a++){
     int j=i+r.ix(n-i);
     if(apart(x[q[i]],x[p[j]])){std::swap(p[i],p[j]);ok=true;break;}
   }
   if(!ok && i)for(int a=0;a<300000;a++){
     int j=r.ix(i),k=i+r.ix(n-i);
     if(apart(x[q[i]],x[p[j]]) && apart(x[q[j]],x[p[k]])){
       std::swap(p[j],p[k]);std::swap(p[i],p[k]);ok=true;break;
     }
   }
   if(!ok)return i;
 }
 return n;
}
struct Index {
 int n,w;std::vector<uint64_t> row;std::vector<Mask> used;
 Index(int N=0):n(N),w((N+63)/64),row(w*90,0),used(n,Mask{0,0}){}
 void mark(int j,Mask a){
   assert(j>=0 && j<n && apart(a,used[j]));used[j]=join(used[j],a);
   uint64_t b=1ULL<<(j%64);int h=j/64;
   for(uint64_t u=a.l;u;u&=u-1)row[__builtin_ctzll(u)*w+h]|=b;
   for(uint64_t u=a.h;u;u&=u-1)row[(64+__builtin_ctzll(u))*w+h]|=b;
 }
 uint64_t valid(int h)const{return h<w-1||n%64==0?~0ULL:(1ULL<<(n%64))-1;}
 static void cols(Mask a,int* c){
   int k=0;
   for(uint64_t u=a.l;u;u&=u-1)c[k++]=__builtin_ctzll(u);
   for(uint64_t u=a.h;u;u&=u-1)c[k++]=64+__builtin_ctzll(u);
   assert(k==12);
 }
 uint64_t allowed(const int* c,int h)const{
   uint64_t v=valid(h);
   for(int t=0;t<12 && v;t++)v&=~row[c[t]*w+h];
   return v;
 }
 int find(Mask a,R &r)const{
   if(!n)return -1;
   for(int t=0;t<64;t++){int j=r.ix(n);if(apart(a,used[j]))return j;}
   int c[12];cols(a,c);int h=r.ix(w);
   for(int z=0;z<w;z++){
     uint64_t v=allowed(c,h);
     if(v)return 64*h+__builtin_ctzll(v);
     if(++h==w)h=0;
   }
   return -1;
 }
};
extern "C" int third(const Mask* x,const int* p,const int* q,int n,
 const int* a,int m,uint64_t f,int* slot,uint64_t seed,int* stats){
 Index base(n);R r{seed};std::vector<int> owner(n,-1),miss,free;
 for(int j=0;j<n;j++){
   base.mark(j,x[p[j]]);if(q[j]>=0)base.mark(j,x[q[j]]);
   if(base.used[j].l&f)owner[j]=-2;
 }
 Index cur=base;
 for(int i=0;i<m;i++){
   int j=cur.find(x[a[i]],r);slot[i]=j;
   if(j<0)miss.push_back(i);
   else{assert(owner[j]==-1);owner[j]=i;cur.mark(j,x[a[i]]);}
 }
 for(int j=0;j<n;j++)if(owner[j]==-1)free.push_back(j);
 assert(free.size()==miss.size());
 int left=0;
 for(int i:miss){
   if(free.empty())break;
   int c[12];Index::cols(x[a[i]],c);int h=r.ix(base.w),tries=0;
   bool ok=false;
   for(int z=0;z<base.w && tries<128 && !ok;z++){
     uint64_t v=base.allowed(c,h);
     while(v && tries<128 && !ok){
       int j=64*h+__builtin_ctzll(v);v&=v-1;
       int old=owner[j];
       if(old<0)continue;
       tries++;
       int start=r.ix(free.size());
       for(int l=0;l<(int)free.size();l++){
         int k=start+l;if(k>=(int)free.size())k-=free.size();
         int dest=free[k];
         if(apart(x[a[old]],base.used[dest])){
           owner[dest]=old;slot[old]=dest;owner[j]=i;slot[i]=j;
           free[k]=free.back();free.pop_back();ok=true;break;
         }
       }
     }
     if(++h==base.w)h=0;
   }
   if(!ok)left++;
 }
 stats[0]=miss.size();stats[1]=left;
 int fresh=n;
 for(int i=0;i<m;i++)if(slot[i]<0)slot[i]=fresh++;
 assert(fresh==n+left);
 return fresh;
}
static Index skeleton;
extern "C" void init(const Mask* x,const int* p,const int* q,int n,
 const int* a,const int* slot,int m,int nc){
 skeleton=Index(nc);
 for(int j=0;j<n;j++){
   skeleton.mark(j,x[p[j]]);if(q[j]>=0)skeleton.mark(j,x[q[j]]);
 }
 for(int i=0;i<m;i++)skeleton.mark(slot[i],x[a[i]]);
}
extern "C" int group(const Mask* x,const int* ext,int m,uint64_t lo,uint64_t hi,
 int limit,int* slots,uint64_t seed,int* stats){
 Index core=skeleton, reserve(limit-core.n);
 R r{seed};int taken=0,spare=0;Mask W{lo,hi};
 for(int i=0;i<m;i++){
   Mask y=x[ext[i]];
   if(apart(W,y)){slots[i]=-2;continue;}
   int j=core.find(y,r);
   if(j>=0)core.mark(j,y);
   else{
     j=reserve.find(y,r);
     if(j<0){stats[0]=taken;stats[1]=spare;return 0;}
     reserve.mark(j,y);j+=core.n;spare++;
   }
   slots[i]=j;taken++;
 }
 // Independent replay from the prechecked skeleton unions.
 auto used=skeleton.used;used.resize(limit,{0,0});
 for(int i=0;i<m;i++){
   int j=slots[i];Mask y=x[ext[i]];
   if(apart(W,y)){assert(j==-2);continue;}
   assert(j>=0 && j<limit && apart(used[j],y));used[j]=join(used[j],y);
 }
 stats[0]=taken;stats[1]=spare;return 1;
}
'''
(out/"pack.cpp").write_text(src)
subprocess.run(["c++","-O3","-std=c++17","-fPIC","-shared",str(out/"pack.cpp"),
                "-o",str(out/"pack.so")],check=True)
lib=C.CDLL(str(out/"pack.so"))
v, ii, uu = C.c_void_p, C.c_int, C.c_uint64
lib.pairs.argtypes=[v,v,v,ii,uu]
lib.third.argtypes=[v,v,v,ii,v,ii,uu,v,uu,v]
lib.init.argtypes=[v,v,v,ii,v,v,ii,ii]
lib.init.restype=None
lib.group.argtypes=[v,v,ii,uu,uu,ii,v,uu,v]
def pt(a): return a.ctypes.data
def ids(b): return np.flatnonzero(b).astype("<i4")
def digest(a): return hashlib.sha256(a.tobytes()).hexdigest()

# Use the certified two-ear peeling from Turn 4. Compact the two base
# stars, instead of leaving their 2,048 vacancies scattered among mates.
active=ee>=3
assert active.sum()==727540
order=[]
records=[]
audit=hashlib.sha256()
trials=0
worst=0
groups_ok=0
literal=False
classorder=sorted(classes,key=lambda k:(len(classes[k]),k))
for epoch,k in enumerate(classorder):
    if time.monotonic()-t0>255:
        break
    tick=time.monotonic()
    os=sorted(classes[k],key=lambda o:orient[o])
    es=[1<<i for i in range(15) if k>>i&1]
    def distance(pair):
        d=abs(pair[0].bit_length()-pair[1].bit_length())
        return min(d,15-d)
    e,f=max(combinations(es,2),key=distance)
    h=k^e^f
    A=(ear&e)!=0
    B=(ear&f)!=0
    H=(ear&h)!=0
    pq=ids(active&A&B)
    p=ids(active&A&~B)
    q=ids(active&B&~A)
    assert len(p)==len(q)
    seed=1234567+k
    rng=np.random.default_rng(seed)
    rng.shuffle(p)
    assert lib.pairs(pt(x),pt(p),pt(q),len(p),seed)==len(q)
    p=np.r_[pq,p]
    q=np.r_[np.full(len(pq),-1,np.int32),q]
    sh=rng.permutation(len(p))
    p,q=p[sh],q[sh]
    n=len(p)
    c=ids(active&H&~A&~B)
    rng.shuffle(c)
    c=c[np.argsort(-ee[c],kind="stable")]
    cs=np.empty_like(c)
    stats=np.zeros(2,np.int32)
    nc=lib.third(pt(x),pt(p),pt(q),n,pt(c),len(c),h,pt(cs),seed+1,pt(stats))
    assert nc==n+int(stats[1])
    print("class",k,"orbits",len(os),"star size",n,"third misses before/after augmentation",
          stats.tolist(),"reserve",M-nc,flush=True)
    if nc>M:
        continue
    ext=ids(active&~(A|B|H))
    rng.shuffle(ext)
    ext=ext[np.argsort(-ee[ext],kind="stable")]
    footprint=np.zeros(len(x),np.uint8)
    for arr in (p,q[q>=0],c,ext):
        np.add.at(footprint,arr,1)
    assert np.array_equal(footprint,active)
    base=np.zeros((nc,2),dtype=np.uint64)
    base[:n]=x[p]
    good=ids(q>=0)
    assert not np.any(base[good]&x[q[good]])
    base[good]|=x[q[good]]
    assert len(np.unique(cs))==len(cs) and not np.any(base[cs]&x[c])
    base[cs]|=x[c]
    lib.init(pt(x),pt(p),pt(q),n,pt(c),pt(cs),len(c),nc)
    np.savez(out/f"skeleton-{k}.npz",p=p,q=q,c=c,slots=cs,extra_order=ext)
    slots=np.empty_like(ext)
    successes=[]
    failed=[]
    sizes=[]
    # A bin certificate for the union mask proves every individual anchor
    # in the group. Delay all removals until the end of this class.
    stack=[os[i:i+64] for i in range(0,len(os),64)][::-1]
    while stack and time.monotonic()-t0<258:
        block=stack.pop()
        w=0
        for o in block:
            w|=orient[o]
        gseed=71234567+int(block[0])+100000*len(block)
        ok=lib.group(pt(x),pt(ext),len(ext),w&((1<<64)-1),w>>64,M,
                     pt(slots),gseed,pt(stats))
        trials+=1
        if ok:
            successes.extend(block)
            sizes.append(len(block))
            row=(k,block,hex(w),gseed,digest(slots),tuple(map(int,stats)))
            audit.update((repr(row)+"\n").encode())
            records.append(row)
            groups_ok+=1
            worst=max(worst,int(stats[1]))
            if not literal:
                np.savez(out/"literal-group.npz",earmask=k,anchors=np.asarray(block,np.int32),
                         union_mask=np.array([w&((1<<64)-1),w>>64],dtype="<u8"),extra_slots=slots)
                literal=True
        elif len(block)==1:
            failed.extend(block)
        else:
            cut=len(block)//2
            stack.extend((block[cut:],block[:cut]))
    for o in successes:
        active[st[o]:st[o+1]]=False
    order.extend(successes)
    print("class result",k,"certified",len(successes),"failed singletons",len(failed),
          "untested",sum(map(len,stack)),"max certified block",max(sizes,default=0),
          "remaining three-ear orbits",4696-len(order),"class seconds",
          round(time.monotonic()-tick,2),"elapsed",round(time.monotonic()-t0,1),flush=True)

(out/"group-recipes.txt").write_text("".join(repr(row)+"\n" for row in records))
np.save(out/"three-ear-order.npy",np.array(order,dtype="<i4"))
pending=[o for o in range(528,5224) if active[st[o]]]
lefttri=int(np.sum(active&(ee==3)))
print("verified anchor groups",groups_ok,"group trials",trials,
      "largest number of extras placed in reserve",worst,
      "three-ear orbits peeled",len(order),"three-ear triangulations left",lefttri,
      "total residual triangulations",int(active.sum()),"group digest",audit.hexdigest())
print("pending orbit IDs (first 80)",pending[:80])
print("exact residual upper bound using Turn 1's 6,551 high-ear bins of weight 30",
      "and singleton-orbit bins:",6551*30+lefttri,
      "within target:",6551*30+lefttri<=M,flush=True)
```
