```python
import ctypes as ct
import subprocess
import tempfile
import time
from functools import cache
from pathlib import Path
import numpy as np

start = time.monotonic()
tmp = tempfile.TemporaryDirectory()
p = Path(tmp.name)
(p/"match.cpp").write_text(r'''
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <vector>
using U = uint64_t;
struct M { U a,b; };
struct Pool {
    int n;
    std::vector<M> t;
    Pool(int m): n(1) {
        while(n<m) n*=2;
        t.resize(2*n);
    }
    void put(int j,M x){ t[n+j]=x; }
    void pull(int k){ t[k]={t[2*k].a&t[2*k+1].a,t[2*k].b&t[2*k+1].b}; }
    void clear(){ std::fill(t.begin(),t.end(),M{~U(0),~U(0)}); }
    void build(){ for(int k=n-1;k;k--)pull(k); }
    int find(M x,int k=1) const {
        if((x.a&t[k].a)|(x.b&t[k].b)) return -1;
        if(k>=n)return k-n;
        int j=find(x,2*k);
        return j>=0?j:find(x,2*k+1);
    }
    void erase(int j) {
        int k=n+j; t[k]={~U(0),~U(0)};
        while((k/=2)>0){
            M old=t[k]; pull(k);
            if(old.a==t[k].a && old.b==t[k].b)break;
        }
    }
};
// Each phase uses disjoint augmenting paths. A phase with no augmentation
// gives the alternating-reachability minimum cover.
extern "C" int solve(int n,int m,const U *al,const U *ah,const U *bl,const U *bh,
                     int *ma,unsigned char *ca,unsigned char *cb) {
    std::fill(ma,ma+n,-1);
    std::vector<int> mb(m,-1),xs,ys;
    Pool free(m),used(m);
    free.clear();
    for(int j=0;j<m;j++)free.put(j,{bl[j],bh[j]});
    free.build();
    int size=0;
    for(int i=0;i<n;i++){
        int j=free.find({al[i],ah[i]});
        if(j>=0){ ma[i]=j; mb[j]=i; free.erase(j); ++size; }
    }
    for(;;){
        if(size==n || size==m){
            std::fill(ca,ca+n,(unsigned char)(size==n));
            std::fill(cb,cb+m,(unsigned char)(size!=n));
            break;
        }
        free.clear(); used.clear();
        for(int j=0;j<m;j++)(mb[j]<0?free:used).put(j,{bl[j],bh[j]});
        free.build(); used.build();
        std::fill(ca,ca+n,1); std::fill(cb,cb+m,0);
        int aug=0;
        for(int root=0;root<n;root++)if(ma[root]<0){
            xs.clear(); ys.clear(); xs.push_back(root); ca[root]=0;
            while(!xs.empty()){
                int i=xs.back(); M x{al[i],ah[i]};
                int j=free.find(x);
                if(j>=0){
                    free.erase(j); ys.push_back(j);
                    assert(xs.size()==ys.size());
                    for(size_t h=0;h<xs.size();h++){
                        ma[xs[h]]=ys[h]; mb[ys[h]]=xs[h];
                    }
                    ++aug; break;
                }
                j=used.find(x);
                if(j<0){
                    xs.pop_back(); if(!ys.empty())ys.pop_back();
                } else {
                    used.erase(j); cb[j]=1;
                    int v=mb[j]; assert(v>=0 && ca[v]);
                    ca[v]=0; ys.push_back(j); xs.push_back(v);
                }
            }
        }
        size+=aug;
        if(!aug)break;
    }
    int cover=0;
    free.clear();
    for(int j=0;j<m;j++){
        cover+=cb[j]; if(!cb[j])free.put(j,{bl[j],bh[j]});
    }
    free.build();
    for(int i=0;i<n;i++){
        cover+=ca[i];
        if(!ca[i])assert(free.find({al[i],ah[i]})<0);
    }
    assert(cover==size);
    return size;
}
''')
subprocess.run(["c++","-std=c++17","-O3","-shared","-fPIC",str(p/"match.cpp"),
                "-o",str(p/"match.so")], check=True)
solve = ct.CDLL(str(p/"match.so")).solve
ptr = np.ctypeslib.ndpointer
solve.argtypes = [ct.c_int,ct.c_int]+[ptr(np.uint64,ndim=1,flags="C_CONTIGUOUS")]*4+[
    ptr(np.int32,ndim=1,flags="C_CONTIGUOUS")]+[ptr(np.uint8,ndim=1,flags="C_CONTIGUOUS")]*2
solve.restype = ct.c_int

n = 15
mask = (1<<45)-1
wrap = sum(1<<(15*k+14) for k in range(6))
def bit(i,j):
    i,j = sorted((i%n,j%n))
    d = j-i
    if d>7: i,d = j,15-d
    return 0 if d<2 else 1<<((d-2)*15+i)
def rot(x):
    return ((x & ~wrap)<<1) | ((x & wrap)>>14)
@cache
def tri(i,j):
    if j-i<=1: return (0,)
    return tuple(x|y|b for k in range(i+1,j) for b in (bit(i,k)|bit(k,j),)
                 for x in tri(i,k) for y in tri(k,j))
ts = tri(0,14)
tri.cache_clear()
ea,eb = bit(14,1),bit(0,2)
aa = [x for x in ts if x&ea]
bb = [rot(x) for x in aa]
assert len(ts)==742900 and len(aa)==208012 and set(bb)=={x for x in ts if x&eb}
assert all(not (a&b) for a,b in zip(aa,bb))
def split(xs):
    return (np.fromiter((x&mask for x in xs),np.uint64,len(xs)),
            np.fromiter((x>>45 for x in xs),np.uint64,len(xs)))
a0,a1 = split(aa)
b0,b1 = split(bb)
outside = [t for t in ts if not t&(ea|eb)]
v0,v1 = split(outside)
def allows(lo,hi,c):
    return ((lo & np.uint64(c&mask)) | (hi & np.uint64(c>>45)))==0
def bin_degree(lo,hi):
    F = {(i,1):np.ones(len(lo),np.uint32) for i in range(1,14)}
    for h in range(2,14):
        for i in range(1,15-h):
            v = np.zeros(len(lo),np.uint32)
            for k in range(1,h): v += F[i,k]*F[i+k,h-k]
            c = bit(i,i+h)
            F[i,h] = v*allows(lo,hi,c|rot(c))
    return F[1,13]
isolates = []
for i in range(0,len(v0),8192):
    ix = np.flatnonzero(bin_degree(v0[i:i+8192],v1[i:i+8192])==0)+i
    isolates.extend(outside[j] for j in ix)
def encode(arr):
    return int.from_bytes(np.packbits(arr,bitorder="little").tobytes(),"little")
def decode(x,m):
    return np.flatnonzero(np.unpackbits(
        np.frombuffer(x.to_bytes((m+7)//8,"little"),dtype=np.uint8),
        bitorder="little",count=m))
def tables(lo,hi):
    return [encode(~allows(lo,hi,1<<j)) for j in range(90)]
ta,tb = tables(a0,a1),tables(b0,b1)
def survivors(zs):
    a=b=(1<<len(aa))-1
    for z in zs:
        x=y=0
        while z:
            w=z&-z
            j=w.bit_length()-1
            x |= ta[j]; y |= tb[j]
            z ^= w
        a &= x; b &= y
    return decode(a,len(aa)),decode(b,len(bb))
def completion(ia,ib,c):
    # Core-first ordering puts the large edge-free core/core rectangle together.
    ia=ia[np.argsort(allows(a0[ia],a1[ia],c),kind="stable")]
    ib=ib[np.argsort(allows(b0[ib],b1[ib],c),kind="stable")]
    x,h,y,g = a0[ia],a1[ia],b0[ib],b1[ib]
    ma=np.empty(len(ia),np.int32)
    ca=np.empty(len(ia),np.uint8); cb=np.empty(len(ib),np.uint8)
    nu=solve(len(ia),len(ib),x,h,y,g,ma,ca,cb)
    ok=ma>=0; j=ma[ok]
    assert len(np.unique(j))==len(j)==nu==int(ca.sum()+cb.sum())
    assert not np.any((x[ok]&y[j]) | (h[ok]&g[j]))
    return nu,ia[ca==0],ib[cb==0]
cases=[(d,s) for d in range(2,8) for s in range(n)
       if s<=(1-s-d)%n and not(d==2 and s in (0,14))]
print("Distinct outsiders with no rotation bin:",len(isolates),flush=True)
print("(start,length) |Z_isolated| |A_Z| |B_Z| nu BEST (matching and cover checked)",flush=True)
for d,s in cases:
    c=bit(s,s+d)
    zs=[z for z in isolates if z&c]
    ia,ib=survivors(zs) if zs else (np.arange(len(aa)),np.arange(len(bb)))
    if not zs:
        print((s,d),0,len(ia),len(ib),len(aa),len(aa),"rotation",flush=True)
        continue
    nu,pa,pb=completion(ia,ib,c)
    total=len(zs)+len(pa)+len(pb)
    print((s,d),len(zs),len(ia),len(ib),nu,total,flush=True)
    if total>len(aa):
        fam=zs+[aa[i] for i in pa]+[bb[j] for j in pb]
        assert len(set(fam))==len(fam)
        # All within-part pairs meet on their star chord. Check all cross pairs in bulk.
        for arr,other in ((zs,[aa[i] for i in pa]),(zs,[bb[j] for j in pb]),
                          ([aa[i] for i in pa],[bb[j] for j in pb])):
            lo,hi=split(other)
            for x in arr:
                assert not np.any(allows(lo,hi,x))
        print("COUNTEREXAMPLE masks (length-2)*15+clockwise_start:",fam,flush=True)
        break
    if time.monotonic()-start>235:
        print("Time checkpoint",flush=True)
        break
print("Seconds",round(time.monotonic()-start,1),flush=True)
```
