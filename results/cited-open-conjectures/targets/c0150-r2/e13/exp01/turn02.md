```python
from pathlib import Path
import math
import os
import shutil
import subprocess
import sys
import time

run = Path("/home/runner/work/_temp/w/ps31-8tnfgusf")
assert (run / "limbs.npz").is_file()

cpp = r"""
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <vector>
using U = uint64_t;
using W = uint32_t;
constexpr W p = 998244353;
static int nr[16];
static std::vector<W> row[16], col[16];
struct Moments { W x[2][31]; };
static Moments initial;
extern "C" void moments(const W* m) {
    for(int t=0;t<2;t++) for(int j=0;j<31;j++) initial.x[t][j]=m[t*31+j];
}
extern "C" void table(int k,int n,const W* h) {
    nr[k]=n;
    row[k].assign(h,h+size_t(n)*2*(k+1));
    col[k].resize(row[k].size());
    for(int v=0;v<n;v++) for(int t=0;t<2;t++) for(int j=0;j<=k;j++)
        col[k][(t*(k+1)+j)*n+v]=h[(v*2+t)*(k+1)+j];
}
static U choose(int n,int r) {
    if(n<r) return 0;
    r=std::min(r,n-r);
    U z=1;
    for(int i=1;i<=r;i++) z=z*(n-r+i)/i;
    return z;
}
struct Search {
    int a[30], start[30], deg[30];
    U pref[31], *out;
    Search(const int* s,int n,U* dest):out(dest) {
        pref[0]=1;
        for(int i=0;i<n;i++) {
            a[i]=s[i];
            start[i]=(i && a[i-1]==a[i])?start[i-1]:i;
            deg[i]=(i?deg[i-1]:0)+a[i];
            int h=i-start[i]+1;
            pref[i+1]=pref[start[i]]*choose(nr[a[i]]+h-1,h);
        }
    }
    template<int T> void leaves(int lo,int hi,const Moments& m) {
        int k=a[0], n=nr[k];
        constexpr int B=128;
        for(int v=lo;v<hi;v+=B) {
            alignas(64) U acc[T][B]={};
            int len=std::min(B,hi-v);
            for(int t=0;t<T;t++) {
                for(int j=0;j<=k;j++) {
                    const W* data=col[k].data()+(t*(k+1)+j)*n+v;
                    U c=m.x[t][j];
                    for(int h=0;h<len;h++) acc[t][h]+=c*data[h];
                }
            }
            // k+1 <= 16, so the complete dot product fits uint64_t.
            for(int h=0;h<len;h++) {
                if constexpr(T==2) out[h]=((acc[0][h]%p)<<30)|(acc[1][h]%p);
                else out[h]=acc[0][h]%p;
            }
            out+=len;
        }
    }
    template<int T> void walk(int i,int lower,U left,U right,const Moments& m) {
        if(i==0) { leaves<T>(lower+int(left),lower+int(right),m); return; }
        int k=a[i], n=nr[k], g=start[i], h=i-g+1;
        U pre=pref[g], all=pre*choose(n-lower+h-1,h);
        assert(left<right && right<=all);
        auto skip=[&](int v)->U { return all-pre*choose(n-v+h-1,h); };
        int v=lower;
        if(left) {
            if(h==1) v+=int(left/pre);
            else {
                int end=n;
                while(v+1<end) {
                    int mid=v+(end-v)/2;
                    if(skip(mid)<=left) v=mid; else end=mid;
                }
            }
        }
        U at=skip(v);
        for(;at<right;v++) {
            assert(v<n);
            U next=at+pre*choose(n-v+h-2,h-1);
            Moments child;
            int d=deg[i-1];
            for(int t=0;t<T;t++) {
                const W* b=row[k].data()+(v*2+t)*(k+1);
                for(int j=0;j<=d;j++) {
                    U z=0;
                    for(int e=0;e<=k;e++) z+=U(b[e])*m.x[t][j+e];
                    child.x[t][j]=z%p;
                }
            }
            walk<T>(i-1,a[i-1]==k?v:0,std::max(left,at)-at,
                    std::min(right,next)-at,child);
            at=next;
        }
    }
};
extern "C" void block(const int* a,int n,U left,U right,int t,U* dst) {
    Search s(a,n,dst);
    assert(right<=s.pref[n] && s.deg[n-1]==30 && left<right);
    if(t==2) s.walk<2>(n-1,0,left,right,initial);
    else s.walk<1>(n-1,0,left,right,initial);
    assert(s.out==dst+(right-left));
}
"""
build = subprocess.run([shutil.which("c++"), "-std=c++17", "-O3", "-march=native",
                        "-fPIC", "-shared", "-x", "c++", "-", "-o", str(run/"eval31.so")],
                       input=cpp, text=True, capture_output=True)
if build.returncode:
    raise RuntimeError(build.stderr)

module = r'''
from pathlib import Path
import bisect
import ctypes as ct
from collections import Counter
from math import comb, prod
import numpy as np

run=Path(__file__).resolve().parent
p=998244353
def profiles(n,k):
    if n==0: yield ()
    for v in range(min(n,k),0,-1):
        for r in profiles(n-v,v): yield (v,)+r

lib=ct.CDLL(str(run/"eval31.so"))
VP=ct.c_void_p
lib.table.argtypes=[ct.c_int,ct.c_int,VP]
lib.moments.argtypes=[VP]
lib.block.argtypes=[VP,ct.c_int,ct.c_uint64,ct.c_uint64,ct.c_int,VP]
lib.table.restype=lib.moments.restype=lib.block.restype=None
M=np.array([[pow(1-pow(q,j,p),-1,p) for j in range(1,32)] for q in (3,9)],np.uint32)
lib.moments(M.ctypes.data)
H,W={},{}
with np.load(run/"limbs.npz") as f:
    for k in range(1,16):
        H[k]=np.ascontiguousarray(f["H"+str(k)])
        W[k]=f["W"+str(k)]
        lib.table(k,len(W[k]),H[k].ctypes.data)
P=list(profiles(30,15))
A=[np.array(a,np.int32) for a in P]
def count(a):
    return prod(comb(len(W[k])+v-1,v) for k,v in Counter(a).items())
size=[count(a) for a in P]
base=[0]
for s in size: base.append(base[-1]+s)
assert base[-1]==40330829030
def block(i,l,r,t=2,dst=None):
    if not (0<=i<len(P) and 0<=l<r<=size[i] and t in (1,2)):
        raise ValueError((i,l,r,t))
    if dst is None: dst=np.empty(r-l,np.uint64)
    assert dst.dtype==np.uint64 and dst.flags.c_contiguous and len(dst)==r-l
    lib.block(A[i].ctypes.data,len(P[i]),l,r,t,dst.ctypes.data)
    return dst

def unrank(i,x):
    a=P[i]
    assert 0<=x<size[i]
    ids=[0]*len(a)
    for j in reversed(range(len(a))):
        k=a[j]; n=len(W[k])
        lo=ids[j+1] if j+1<len(a) and a[j+1]==k else 0
        g=j
        while g and a[g-1]==k: g-=1
        h=j-g+1; pre=count(a[:g]); total=pre*comb(n-lo+h-1,h)
        def skip(v): return total-pre*comb(n-v+h-1,h)
        end=n
        while lo+1<end:
            mid=(lo+end)//2
            if skip(mid)<=x: lo=mid
            else: end=mid
        x-=skip(lo); ids[j]=lo
    assert x==0
    return ids

def encoding(i,x):
    return tuple(int(W[k][v]) for k,v in zip(P[i],unrank(i,x)))

def reference(i,x):
    ids=unrank(i,x); out=0
    for t in range(2):
        f=[1]
        for k,v in zip(P[i],ids):
            b=list(map(int,H[k][v,t]))
            z=[0]*(len(f)+k)
            for u,fu in enumerate(f):
                for j,bj in enumerate(b): z[u+j]+=fu*bj
            f=[v%p for v in z]
        out=(out<<30) | (sum(v*int(m) for v,m in zip(f,M[t]))%p)
    return out
'''
(run/"ps31_native.py").write_text(module)
sys.path.insert(0,str(run))
import ps31_native as s
import numpy as np

# Every pilot entry has rank 0..cap-1 in its profile: all tail indices are 0.
pilot=np.load(run/"pilot-keys.npy",mmap_mode="r")
j=0
for i,a in enumerate(s.P):
    n=min(1024,len(s.W[a[0]]))
    assert np.array_equal(s.block(i,0,n),pilot[j:j+n])
    j+=n
assert j==len(pilot)
rng=np.random.default_rng(31211)
for i in list(rng.integers(len(s.P),size=80))+[0,s.P.index((10,10,10))]:
    for x in (0,int(rng.integers(s.size[i])),s.size[i]-1):
        assert int(s.block(i,x,x+1)[0])==s.reference(i,x)
print("Validated native generation against all pilot keys and independent rank checks.",flush=True)

# Pool disjoint canonical ranges with the entire pilot, not just comparisons
# within each new range. Use sorted joint keys to count first-point pairs.
ranges=[]
for a in ((15,15),(10,10,10),(8,8,7,7)):
    i=s.P.index(a)
    n=min(1<<23,s.size[i]-min(1024,len(s.W[a[0]])))
    l=s.size[i]-n
    ranges.append((i,l,l+n))
total=j+sum(r-l for _,l,r in ranges)
keys=np.empty(total,np.uint64)
keys[:j]=pilot
for i,l,r in ranges:
    clock=time.monotonic()
    s.block(i,l,r,dst=keys[j:j+r-l])
    sec=time.monotonic()-clock
    assert int(keys[j])==s.reference(i,l) and int(keys[j+r-l-1])==s.reference(i,r-1)
    print("profile, local ranks, seconds, Mjoint/s:",s.P[i],(l,r),round(sec,3),
          round((r-l)/1e6/sec,2),flush=True)
    j+=r-l
assert j==total
keys.sort()
joint_pairs=[]
first_pairs=0
previous=-1
carry=0
for lo in range(0,total,1<<20):
    k=keys[lo:lo+(1<<20)]
    v,c=np.unique(k>>30,return_counts=True)
    first_pairs+=int((c*(c-1)//2).sum())
    if int(v[0])==previous:
        first_pairs+=carry*int(c[0])
        if len(c)==1: c[-1]+=carry
    previous=int(v[-1]); carry=int(c[-1])
    ix=np.flatnonzero(k[1:]==k[:-1])
    joint_pairs.extend(map(int,k[ix]))
    if lo and keys[lo-1]==k[0]: joint_pairs.append(int(k[0]))
print("global classes tested:",total,"q3 tied pairs:",first_pairs,
      "number of distinct joint keys:",total-len(joint_pairs),flush=True)
for key in sorted(set(joint_pairs)):
    pilot_pos=np.flatnonzero(pilot==key)
    ends=np.cumsum([min(1024,len(s.W[a[0]])) for a in s.P])
    ids=[]
    for pos in pilot_pos:
        i=int(ends.searchsorted(pos,side="right"))
        ids.append((i,int(pos)-(int(ends[i-1]) if i else 0)))
    for i,l,r in ranges:
        for lo in range(l,r,1<<20):
            z=s.block(i,lo,min(r,lo+(1<<20)))
            ids.extend((i,lo+int(h)) for h in np.flatnonzero(z==key))
    print("joint tie:",(key>>30,key%2**30),"global IDs and centroid limbs:",
          [(s.base[i]+x,s.encoding(i,x)) for i,x in ids],flush=True)
print("additional tested ranges (global, half-open):",
      [(s.base[i]+l,s.base[i]+r) for i,l,r in ranges])
print("working-volume free GiB:",shutil.disk_usage(run).free//2**30)
```
