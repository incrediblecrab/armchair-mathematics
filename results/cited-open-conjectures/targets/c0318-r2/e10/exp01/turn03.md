```python
import ctypes as C
import shutil
import subprocess
import tempfile
import time
from functools import lru_cache
from pathlib import Path
import numpy as np

# Rebuild from scratch: the runner did not preserve Turn 1's directory.
t0 = time.monotonic()
out = Path(tempfile.mkdtemp(prefix="kalai15-", dir=".")).resolve()
M = 208012
def chord(i,j):
    d = (j-i)%15
    if d>7: i,d=j,15-d
    return 1 << (15*(d-2)+i)
@lru_cache(None)
def tris(i,j):
    if j-i<=2: return (0,)
    ans=[]
    for k in range(i+1,j):
        b=(chord(i,k) if k>i+1 else 0)|(chord(k,j) if j>k+1 else 0)
        ans.extend(b|a|c for a in tris(i,k) for c in tris(k,j))
    return ans
U=set(tris(0,14)); tris.cache_clear()
assert len(U)==742900
top=sum(1<<(15*d+14) for d in range(6))
ref=[chord(-i%15,(-i-d)%15) for d in range(2,8) for i in range(15)]
def orb(t):
    s=t;y=0
    while s:
        b=s&-s;y|=ref[b.bit_length()-1];s^=b
    g=[]
    for z in (t,y):
        for _ in range(15):
            g.append(z);z=((z&~top)<<1)|((z&top)>>14)
    return list(dict.fromkeys(g))
rep=[]
while U:
    t=U.pop();g=orb(t);U.difference_update(g);rep.append(min(g))
rep.sort(key=lambda t:((t&32767).bit_count(),t))
X=[];st=[0]
for t in rep:
    X.extend(orb(t));st.append(len(X))
st=np.array(st,np.int32)
x=np.array([(t&((1<<64)-1),t>>64) for t in X],dtype="<u8")
ne=np.array([(t&32767).bit_count() for t in rep],np.int8)
ee=np.repeat(ne,np.diff(st))
ear=x[:,0]&32767
assert len(X)==742900 and np.all(np.diff(st)>0) and all(t.bit_count()==12 for t in X)
np.savez(out/"universe.npz",masks=x,starts=st,ears=ne)
print("Rebuilt",len(rep),"orbits; compiler:",shutil.which("c++"),flush=True)

src=r'''
#include <algorithm>
#include <cstdint>
#include <vector>
#include <cassert>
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
static inline int cols(Mask a,int* c){
 int n=0;
 for(uint64_t u=a.l;u;u&=u-1)c[n++]=__builtin_ctzll(u);
 for(uint64_t u=a.h;u;u&=u-1)c[n++]=64+__builtin_ctzll(u);
 return n;
}
struct Index {
 int n,w;std::vector<uint64_t> row;
 Index(int N):n(N),w((N+63)/64),row(w*90,0){}
 void mark(int j,Mask a){
   int c[90];int k=cols(a,c);const uint64_t b=1ULL<<(j%64);
   for(int i=0;i<k;i++)row[c[i]*w+j/64]|=b;
 }
 uint64_t valid(int h){return h<w-1||n%64==0?~0ULL:(1ULL<<(n%64))-1;}
};
extern "C" int pack(const Mask* x,const int* p,const int* q,int n,const int* a,int m,
                    int* slot,int* margin,int maxaudit,uint64_t seed,int* stats){
 R r{seed}; Index I(n);std::vector<Mask> used(n);std::vector<int> miss;
 for(int j=0;j<n;j++){
   Mask u=p[j]<0?Mask{0,0}:x[p[j]];
   if(q[j]>=0){assert(apart(u,x[q[j]]));u=join(u,x[q[j]]);}
   used[j]=u;I.mark(j,u);
 }
 for(int i=0;i<m;i++){
   Mask u=x[a[i]];int j=-1;
   for(int z=0;z<80;z++){int k=r.ix(n);if(apart(u,used[k])){j=k;break;}}
   if(j<0){
     int c[12],k=cols(u,c);assert(k==12);int h=r.ix(I.w);
     for(int z=0;z<I.w;z++){
       uint64_t v=I.valid(h);
       for(int t=0;t<k && v;t++)v&=~I.row[c[t]*I.w+h];
       if(v){j=64*h+__builtin_ctzll(v);break;}
       if(++h==I.w)h=0;
     }
   }
   slot[i]=j;
   if(j<0)miss.push_back(i);else{assert(apart(u,used[j]));used[j]=join(used[j],u);I.mark(j,u);}
 }
 Index J(miss.size());
 for(int i=0;i<(int)miss.size();i++)J.mark(i,x[a[miss[i]]]);
 int tested=0,bad=0;
 for(int si:miss){
   if(tested>=maxaudit)break;
   int c[12];cols(x[a[si]],c);
   int req=0,empty=0;
   for(int h=0;h<J.w;h++){
     uint64_t v=0;for(int f:c)v|=J.row[f*J.w+h];req+=__builtin_popcountll(v);
   }
   for(int h=0;h<I.w && empty<req;h++){
     uint64_t v=0;for(int f:c)v|=I.row[f*I.w+h];empty+=__builtin_popcountll(~v&I.valid(h));
   }
   margin[si]=empty-req;bad+=empty<req;tested++;
 }
 stats[0]=miss.size();stats[1]=tested;stats[2]=bad;
 return bad==0 && tested==(int)miss.size();
}
'''
(out/"pack.cpp").write_text(src)
subprocess.run(["c++","-O3","-std=c++17","-fPIC","-shared",str(out/"pack.cpp"),"-o",str(out/"pack.so")],check=True)
lib=C.CDLL(str(out/"pack.so")); v=C.c_void_p; i32=C.c_int; u64=C.c_uint64
lib.pair2.argtypes=[v,v,v,i32,u64]
lib.pack.argtypes=[v,v,v,i32,v,i32,v,v,i32,u64,v]
def pt(a):return a.ctypes.data
def ids(b):return np.flatnonzero(b).astype(np.int32)
@lru_cache(maxsize=4)
def skeleton(e,f):
    A=(ear&e)!=0;B=(ear&f)!=0
    both=ids(A&B);p=ids(A&~B);q=ids(B&~A)
    assert len(p)==len(q) and len(both)+len(p)==M
    seed=1234567+e+f
    rng=np.random.default_rng(seed);rng.shuffle(p)
    assert lib.pair2(pt(x),pt(p),pt(q),len(p),seed)==len(q)
    assert not np.any(x[p]&x[q])
    p=np.r_[both,p];q=np.r_[np.full(len(both),-1,np.int32),q]
    sh=rng.permutation(len(p))
    return p[sh],q[sh]
active=np.ones(len(x),bool);order=[]
todo=[341,6,8,10,11,13,14,15,25,33,34,35,36,37,38,42,43,47,50,57,58,
      528,529,570,628,728,1028,1528,2528,3528,4528]
# Mix three-ear pilots into the batch; failed branches never justify removal.
todo=todo[:4]+todo[-10:]+todo[4:-10]
for o in todo:
    if time.monotonic()-t0>235:break
    now=time.monotonic()
    t=int(st[o])
    es=[1<<j for j in range(15) if int(ear[t])>>j&1]
    # Prefer the two most widely separated ear tips.
    def dist(p):
        d=abs(p[0].bit_length()-p[1].bit_length());return min(d,15-d)
    from itertools import combinations
    e,f=max(combinations(es,2),key=dist)
    p,q=skeleton(e,f)
    p=p.copy();q=q.copy();p[~active[p]]=-1;q[(q>=0)&~active[q]]=-1
    meets=((x[:,0]&x[t,0])|(x[:,1]&x[t,1]))!=0
    a=ids(active&meets&((ear&(e|f))==0))
    seed=8881+o;rng=np.random.default_rng(seed);rng.shuffle(a)
    a=a[np.argsort(-ee[a],kind="stable")]
    slots=np.empty_like(a);margin=np.full(len(a),-2**30,np.int32);stats=np.zeros(3,np.int32)
    ok=lib.pack(pt(x),pt(p),pt(q),M,pt(a),len(a),pt(slots),pt(margin),12000,seed,pt(stats))
    assert np.count_nonzero(slots<0)==stats[0]
    # Replay bin unions and certify that all active pool members occur.
    used=np.zeros((M,2),dtype=np.uint64)
    footprint=np.zeros(len(x),np.int8)
    for arr in (p,q):
        g=arr>=0;assert not np.any(used[g]&x[arr[g]])
        used[g]|=x[arr[g]];np.add.at(footprint,arr[g],1)
    np.add.at(footprint,a,1)
    assert np.array_equal(footprint,active&meets)
    jj=ids(slots>=0);jj=jj[np.argsort(slots[jj],kind="stable")]
    if len(jj):
        ss=slots[jj];starts=np.r_[True,ss[1:]!=ss[:-1]]
        dep=np.arange(len(jj))-np.maximum.accumulate(np.where(starts,np.arange(len(jj)),0))
        for d in range(dep.max()+1):
            h=jj[dep==d];s=slots[h];assert not np.any(used[s]&x[a[h]])
            used[s]|=x[a[h]]
    if ok:
        assert stats[0]==stats[1] and np.all(margin[slots<0]>=0)
        np.savez(out/f"anchor-{o}.npz",representative=t,pivots=p,mates=q,extras=a,
                 slots=slots,branch_lower_margins=margin[slots<0],prior=np.array(order,np.int32))
        order.append(o);active[st[o]:st[o+1]]=False
    print("orbit",o,"ears",len(es),"pool",int(footprint.sum()),"extras",len(a),
          "(missed,tested,bad)",stats.tolist(),"certified",bool(ok),
          "seconds",round(time.monotonic()-now,2),flush=True)
np.save(out/"anchor-order.npy",np.array(order,np.int32))
print("certified order",order,"triangulations peeled",int((~active).sum()),
      "residual",int(active.sum()),"artifacts",out,flush=True)
```
