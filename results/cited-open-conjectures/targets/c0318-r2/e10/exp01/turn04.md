```python
import ctypes as C
import hashlib
import subprocess
import tempfile
import time
from collections import Counter
from functools import lru_cache
from itertools import combinations
from pathlib import Path

import numpy as np

clock = time.monotonic
t0 = clock()
out = Path(tempfile.mkdtemp(prefix="kalai15-t4-", dir=".")).resolve()
M = 208012

def chord(i, j):
    d = (j-i) % 15
    if d > 7:
        i, d = j, 15-d
    return 1 << (15*(d-2)+i)

@lru_cache(None)
def tris(i, j):
    if j-i <= 2:
        return (0,)
    out = []
    for k in range(i+1, j):
        b = (chord(i,k) if k>i+1 else 0) | (chord(k,j) if j>k+1 else 0)
        out.extend(b|a|c for a in tris(i,k) for c in tris(k,j))
    return out

S = set(tris(0,14))
tris.cache_clear()
assert len(S) == 742900
top = sum(1 << (15*d+14) for d in range(6))
ref = [chord(-i%15,(-i-d)%15) for d in range(2,8) for i in range(15)]
def orbit(x):
    y = 0
    z = x
    while z:
        b = z & -z
        y |= ref[b.bit_length()-1]
        z ^= b
    g = []
    for z in (x,y):
        for _ in range(15):
            g.append(z)
            z = ((z & ~top) << 1) | ((z & top) >> 14)
    return list(dict.fromkeys(g))

rep = []
while S:
    t = S.pop()
    g = orbit(t)
    S.difference_update(g)
    rep.append(min(g))
rep.sort(key=lambda t: ((t&32767).bit_count(),t))
X, st = [], [0]
for t in rep:
    X.extend(orbit(t))
    st.append(len(X))
st = np.asarray(st,dtype="<i4")
x = np.asarray([(t&((1<<64)-1),t>>64) for t in X],dtype="<u8")
ne = np.array([(t&32767).bit_count() for t in rep],np.int8)
ee = np.repeat(ne,np.diff(st))
ear = x[:,0]&32767
fans = {sum(chord(i,(i+j)%15) for j in range(2,14)) for i in range(15)}
fan = np.array([t in fans for t in X],np.int8)
assert len(rep)==24834 and len(X)==742900 and np.all(np.diff(st)>0)
assert all(t.bit_count()==12 for t in X) and sum(fan.tolist())==15
fanorb = rep.index(min(fans))
np.savez(out/"universe.npz",masks=x,starts=st,ears=ne)
print("universe",len(X),"orbits",len(rep),"fan orbit",fanorb,flush=True)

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
 int ix(int n){s^=s>>12;s^=s<<25;s^=s>>27;return ((uint64_t)((s*2685821657736338717ULL)>>32)*n)>>32;}
};
extern "C" int pair2(const Mask* x,int* p,const int* q,int n,uint64_t seed){
 R r{seed};
 for(int i=0;i<n;i++){
   bool ok=false;
   for(int a=0;a<128;a++){
     int j=i+r.ix(n-i);
     if(apart(x[q[i]],x[p[j]])){std::swap(p[i],p[j]);ok=true;break;}
   }
   if(!ok)for(int a=0;a<300000;a++){
     int j=r.ix(i),k=i+r.ix(n-i);
     if(i && apart(x[q[i]],x[p[j]]) && apart(x[q[j]],x[p[k]])){
       std::swap(p[j],p[k]);std::swap(p[i],p[k]);ok=true;break;
     }
   }
   if(!ok)return i;
 }
 return n;
}
struct Index {
 int n,w;std::vector<uint64_t> row;std::vector<Mask> used;
 Index(int N):n(N),w((N+63)/64),row(w*90,0),used(n,Mask{0,0}){}
 void mark(int j,Mask a){
   assert(apart(used[j],a));used[j]=join(used[j],a);
   uint64_t b=1ULL<<(j%64);int h=j/64;
   for(uint64_t u=a.l;u;u&=u-1)row[__builtin_ctzll(u)*w+h]|=b;
   for(uint64_t u=a.h;u;u&=u-1)row[(64+__builtin_ctzll(u))*w+h]|=b;
 }
 int find(Mask a,R &r){
   for(int t=0;t<64;t++){int j=r.ix(n);if(apart(a,used[j]))return j;}
   int c[12],k=0;
   for(uint64_t u=a.l;u;u&=u-1)c[k++]=__builtin_ctzll(u);
   for(uint64_t u=a.h;u;u&=u-1)c[k++]=64+__builtin_ctzll(u);
   assert(k==12);
   int h=r.ix(w);
   for(int z=0;z<w;z++){
     uint64_t v=h<w-1||n%64==0?~0ULL:(1ULL<<(n%64))-1;
     for(int t=0;t<k && v;t++)v&=~row[c[t]*w+h];
     if(v)return 64*h+__builtin_ctzll(v);
     if(++h==w)h=0;
   }
   return -1;
 }
};
extern "C" int pack(const Mask* x,const int* p,const int* q,int n,
                    const int* a,int m,int* slot,uint64_t seed){
 R r{seed}; Index I(n);
 for(int j=0;j<n;j++){
   if(p[j]>=0)I.mark(j,x[p[j]]);
   if(q[j]>=0)I.mark(j,x[q[j]]);
 }
 int missed=0;
 for(int k=0;k<m;k++){
   int j=I.find(x[a[k]],r);slot[k]=j;
   if(j<0)missed++;else I.mark(j,x[a[k]]);
 }
 return missed;
}
extern "C" int verify(const Mask* x,const uint8_t* pool,int N,const int* p,
 const int* q,int n,const int* a,int m,const int* slot){
 std::vector<uint8_t> seen(N,0);std::vector<Mask> used(n,Mask{0,0});
 auto add=[&](int i,int j){
   if(i<0||i>=N||seen[i]++||!pool[i])return false;
   if(j<0)return j==-1;
   if(j>=n||!apart(x[i],used[j]))return false;
   used[j]=join(used[j],x[i]);return true;
 };
 for(int j=0;j<n;j++){
   if(p[j]>=0&&!add(p[j],j))return 0;
   if(q[j]>=0&&!add(q[j],j))return 0;
 }
 for(int k=0;k<m;k++)if(!add(a[k],slot[k]))return 0;
 return std::equal(seen.begin(),seen.end(),pool);
}
'''
(out/"pack.cpp").write_text(src)
subprocess.run(["c++","-O3","-std=c++17","-fPIC","-shared",str(out/"pack.cpp"),
                "-o",str(out/"pack.so")],check=True)
lib=C.CDLL(str(out/"pack.so"))
v=C.c_void_p
ii=C.c_int
uu=C.c_uint64
lib.pair2.argtypes=[v,v,v,ii,uu]
lib.pack.argtypes=[v,v,v,ii,v,ii,v,uu]
lib.verify.argtypes=[v,v,ii,v,v,ii,v,ii,v]
def pt(a): return a.ctypes.data
def ids(b): return np.flatnonzero(b).astype("<i4")
def meeting(i):
    return ((x[:,0]&x[i,0])|(x[:,1]&x[i,1]))!=0

@lru_cache(maxsize=24)
def skeleton(e,f):
    A=(ear&e)!=0
    B=(ear&f)!=0
    both=ids(A&B)
    p=ids(A&~B)
    q=ids(B&~A)
    assert len(p)==len(q) and len(both)+len(p)==M
    seed=1234567+e+f
    rng=np.random.default_rng(seed)
    rng.shuffle(p)
    ok=lib.pair2(pt(x),pt(p),pt(q),len(p),seed)
    assert ok==len(q) and not np.any(x[p]&x[q])
    p=np.r_[both,p]
    q=np.r_[np.full(len(both),-1,np.int32),q]
    sh=rng.permutation(len(p))
    return p[sh],q[sh]

def pack(pool,e,f,third,seed,mode):
    P,Q=skeleton(e,f)
    p=P.copy()
    q=Q.copy()
    p[~pool[p]]=-1
    q[(q>=0)&~pool[q]]=-1
    a=ids(pool&((ear&(e|f))==0))
    rng=np.random.default_rng(seed)
    rng.shuffle(a)
    k=ee[a].astype(np.int16)
    if mode==1:
        k=-k
    elif mode==2:
        k[:]=0
    k+=32*fan[a]
    if third:
        k+=64*((ear[a]&third)!=0).astype(np.int16)
    a=a[np.argsort(-k,kind="stable")]
    slots=np.empty_like(a)
    m=lib.pack(pt(x),pt(p),pt(q),M,pt(a),len(a),pt(slots),seed)
    assert m==np.count_nonzero(slots<0)
    assert lib.verify(pt(x),pt(pool),len(x),pt(p),pt(q),M,pt(a),len(a),pt(slots))
    return a[slots<0],(p,q,a,slots)

active=np.ones(len(x),bool)
order=[]
orderhash=hashlib.sha256()
hist=Counter()
records=[]
def signature(data):
    h=hashlib.sha256()
    for a in data:
        h.update(len(a).to_bytes(4,"little"))
        h.update(a.tobytes())
    return h.hexdigest()
def attempt(o,phase):
    t=int(st[o])
    es=[1<<j for j in range(15) if int(ear[t])>>j&1]
    def distance(pair):
        d=abs(pair[0].bit_length()-pair[1].bit_length())
        return min(d,15-d)
    pairs=sorted(combinations(es,2),key=distance,reverse=True)
    pool=active&meeting(t)
    best=None
    for attempt_id in range(1 if phase==2 else 3):
        e,f=pairs[attempt_id%len(pairs)]
        third=int(ear[t])^(e|f)
        seed=8881+int(o)+100000*attempt_id
        miss,data=pack(pool,e,f,third,seed,0)
        if best is None or len(miss)<len(best[0]):
            best=(miss,data,e,f,third,seed)
        if len(miss)<=20:
            break
    miss,data,e,f,third,seed=best
    # Without a missed member we have the parent cover. For each possible
    # missed member y separately, repack the ENTIRE joint meeting pool.
    # This releases mandatory star members that do not meet y.
    children=[]
    ok=True
    if len(miss)>(30 if phase==2 else 50):
        ok=False
    else:
        for y in miss:
            joint=pool&meeting(y)
            childseed=1000001+int(y)
            rem,child=pack(joint,e,f,third,childseed,0)
            if len(rem):
                ok=False
                break
            children.append((int(y),childseed,signature(child)))
    hist[(phase,"tried")]+=1
    if ok:
        parent_sig=signature(data)
        # Exact procedural encoding: initial skeleton, pool determined by
        # prior successful rows, ordering mode 0, and xorshift placement.
        row=(int(o),e,f,third,seed,parent_sig,children)
        records.append(row)
        orderhash.update((repr(row)+"\n").encode())
        if not order or (phase==3 and hist[(3,"ok")]==0):
            np.savez(out/f"literal-parent-{o}.npz",p=data[0],q=data[1],
                     extra=data[2],slot=data[3])
        order.append(int(o))
        active[st[o]:st[o+1]]=False
        hist[(phase,"ok")]+=1
        hist[(phase,"children")]+=len(children)
    return (len(miss),int(fan[miss].sum()),
            int(np.count_nonzero(ear[miss]&third)) if third else 0,len(children),ok)

two=[fanorb]+[o for o in range(528) if o!=fanorb]
for j,o in enumerate(two):
    if clock()-t0>195:
        break
    ans=attempt(o,2)
    if j<8 or (j+1)%75==0:
        print("two-ear",j+1,"orbit",o,
              "(miss,fan,third,certified children,ok)",ans,"cumulative",
              hist[(2,"ok")],"elapsed",round(clock()-t0,1),flush=True)

# Pilot the three-ear packing only after the certified two-ear peeling.
three=[528,529,570,628,728,1028,1528,2528,3528,4528,5223]
three+=list(range(530,570))
for j,o in enumerate(three):
    if clock()-t0>266:
        break
    ans=attempt(o,3)
    if j<12 or (j+1)%10==0:
        print("three-ear",j+1,"orbit",o,
              "(miss,fan,third,certified children,ok)",ans,"elapsed",
              round(clock()-t0,1),flush=True)
(out/"procedural-bins.txt").write_text("".join(repr(r)+"\n" for r in records))
np.save(out/"anchor-order.npy",np.asarray(order,dtype="<i4"))
print("certification totals",dict(hist),"peeled triangulations",int((~active).sum()),
      "residual",int(active.sum()),"order+bin digest",orderhash.hexdigest())
print("uncertified two-ear orbit IDs",[o for o in two if active[st[o]]][:80],
      "certified three-ear orbit IDs",[o for o in order if ne[o]==3],flush=True)
```
