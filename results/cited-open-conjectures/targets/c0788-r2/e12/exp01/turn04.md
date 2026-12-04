```python
import os
for v in ("OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "OMP_NUM_THREADS",
          "VECLIB_MAXIMUM_THREADS", "BLIS_NUM_THREADS"):
    os.environ[v] = "1"

import base64, ctypes as ct, shutil, subprocess, tempfile, time, zlib
from itertools import combinations
from pathlib import Path
from math import comb
import numpy as np
try:
    from threadpoolctl import threadpool_limits
    limit = threadpool_limits(1)
except ImportError:
    pass

cpp = r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <map>
#include <vector>
using namespace std;
using P=array<int,8>;
using U=uint64_t;
struct Occ {P k; int mask;};
static map<P,vector<Occ>> cache;
static map<P,int> ids;
static vector<array<U,35>> masks;
static int lb[19][8][8];
static int ds[]={3,6,9,18};
static unsigned rot(unsigned a,int s,int d){
    return ((a<<s)|(a>>(d-s)))&((1u<<d)-1);
}
extern "C" int init(){
    for(int d:ds) for(int c=1;c<=7;c++) for(int k=0;k<=c;k++) lb[d][c][k]=d;
    for(unsigned m=1;m<(1u<<18);m++){
        int c=__builtin_popcount(m);
        if(c>7) continue;
        for(int d:ds){
            unsigned r[8]={1};
            int n=0;
            for(int x=0;x<18;x++) if(m>>x&1){
                for(int k=++n;k;k--) r[k]|=rot(r[k-1],x%d,d);
            }
            for(int k=0;k<=c;k++) lb[d][c][k]=min(lb[d][c][k],__builtin_popcount(r[k]));
            if(d==3){
                bool ok=false;
                for(int b=0;b<3;b++){
                    bool good=true;
                    for(int k=2;k<c && k<6;k+=2) if(!(r[k]>>(k*b%3)&1)) good=false;
                    ok|=good;
                }
                if(!ok) return -1;
            }
        }
    }
    return 0;
}
static void gen(const P& c,P& k,int i,int rem,vector<Occ>& out){
    if(i<8){
        for(int v=0;v<c[i] && v<=rem;v+=2){
            k[i]=v;
            gen(c,k,i+1,rem-v,out);
        }
        return;
    }
    if(rem) return;
    bool free3=false;
    for(int d:ds){
        int n=0;
        for(int j=0;j<8;j++) n+=lb[d][c[j]][k[j]]-1;
        if(d==3) free3=n>=2;
        else if(n<d-1) return;
    }
    if(free3){out.push_back({k,-1});return;}
    if(find(k.begin(),k.end(),6)!=k.end()) return;
    P a{};
    for(int j=1;j<8;j++) a[j]=k[j]%3;
    auto it=ids.find(a);
    if(it==ids.end()){
        int id=masks.size();
        it=ids.emplace(a,id).first;
        array<U,35> bits{};
        for(int t=0;t<2187;t++){
            int z=t,s=0;
            for(int j=1;j<8;j++){s+=a[j]*(z%3);z/=3;}
            if(s%3==0) bits[t/64]|=U(1)<<(t%64);
        }
        masks.push_back(bits);
    }
    out.push_back({k,it->second});
}
static bool eliminate(const P& c,const P& h){
    auto it=cache.find(c);
    if(it==cache.end()){
        vector<Occ> v;P k{};
        gen(c,k,0,18,v);
        stable_sort(v.begin(),v.end(),[](const Occ&a,const Occ&b){return a.mask<b.mask;});
        it=cache.emplace(c,move(v)).first;
    }
    array<U,35> left;
    left.fill(~U(0));left.back()=(U(1)<<(2187%64))-1;
    for(const Occ&o:it->second){
        int s=0;for(int j=0;j<8;j++) s+=o.k[j]*h[j];
        if(s%18) continue;
        if(o.mask<0) return true;
        const auto& b=masks[o.mask];
        U any=0;for(int j=0;j<35;j++) any|=(left[j]&=~b[j]);
        if(!any) return true;
    }
    return false;
}
extern "C" void run(int n,const uint8_t* h0,const uint8_t* cs,uint8_t* keep){
    for(int i=0;i<n;i++){
        P p{0,1,2,3,4,5,6,7},h,c;auto a=cs+8*i;
        stable_sort(p.begin(),p.end(),[&](int x,int y){return a[x]>a[y];});
        for(int j=0;j<8;j++){h[j]=h0[p[j]];c[j]=a[p[j]];}
        keep[i]=!eliminate(c,h);
    }
}
'''
tmp = tempfile.TemporaryDirectory(prefix="h8_")
work = Path(tmp.name)
(work/"e.cpp").write_text(cpp)
compiler = shutil.which("g++") or shutil.which("clang++")
assert compiler
subprocess.run([compiler,"-O3","-std=c++17","-fPIC","-shared",str(work/"e.cpp"),"-o",str(work/"e.so")],check=True)
lib = ct.CDLL(str(work/"e.so"))
p8 = np.ctypeslib.ndpointer(np.uint8,flags="C_CONTIGUOUS")
lib.run.argtypes = [ct.c_int,p8,p8,p8]
lib.run.restype = None
assert lib.init()==0

aff = [(a,b) for a in (1,5,7,11,13,17) for b in range(18)]
seen, reps = set(), []
for h in combinations(range(18),8):
    if h not in seen:
        reps.append(h)
        seen.update(tuple(sorted((a*y+b)%18 for y in h)) for a,b in aff)
assert len(reps)==436 and len(seen)==comb(18,8)
def w(s):
    return 108*(s%18==0)-36*(s%9==0)-24*(s%6==0)+8*(s%3==0)-3*(s%2==0)+1
W = np.array([[w(s+t) for t in range(18)] for s in range(18)],dtype=np.float64)
assert comb(37,18)*abs(W).max()<2**53
sizes = (np.indices((7,)*4).reshape(4,-1).T+1).astype(np.uint8)
gr = {i:np.flatnonzero(sizes.sum(axis=1)==i) for i in range(4,29)}
place = np.array([8**i for i in range(8)],dtype=np.int32)
def half(h):
    d=np.zeros((1,19,18)); d[0,0,0]=1
    for y in h:
        nxt=np.empty((len(d),7,19,18))
        for m in range(7):
            d[:,1:]+=np.roll(d[:,:-1],y,axis=2)
            nxt[:,m]=d
        d=nxt.reshape(-1,19,18)
    return d
def negative(h,L):
    perms=[tuple(h.index(z) for z in img) for a,b in aff if (a,b)!=(1,0)
           for img in [tuple((a*y+b)%18 for y in h)] if set(img)==set(h)]
    R=half(h[4:])
    ccs=[]
    for l in range(9,29):
        r=37-l; il,ir=gr[l],gr[r]
        lo,hi=max(0,18-r),min(l,18)
        A=L[il,lo:hi+1].reshape(len(il),-1)
        B=np.ascontiguousarray(R[ir,18-hi:19-lo][:,::-1]).reshape(len(ir),-1)
        a,b=np.nonzero((A@B.T)<=0)
        if len(a):
            c=np.column_stack((sizes[il[a]],sizes[ir[b]]))
            if perms:
                key=c@place
                keep=np.ones(len(c),dtype=bool)
                for p in perms: keep &= key<=c[:,p]@place
                c=c[keep]
            ccs.append(c)
    return np.vstack(ccs) if ccs else np.empty((0,8),dtype=np.uint8)

old=None
counts=np.zeros((3,2),dtype=np.int64)
live=[]
start=time.monotonic()
for i,h in enumerate(reps):
    if h[:4]!=old:
        old=h[:4]; L=half(old)@W
    c=negative(h,L)
    keep=np.empty(len(c),np.uint8)
    lib.run(len(c),np.array(h,np.uint8),c,keep)
    idx=np.flatnonzero(keep)
    cap=c.max(axis=1)
    for j in range(3):
        counts[j]+=(np.sum(cap==j+5),np.sum(cap[idx]==j+5))
    live.extend((i,int(v)) for v in c[idx]@place)
    if (i+1)%100==0:
        print("supports",i+1,"counts",counts.tolist(),"seconds",round(time.monotonic()-start,1),flush=True)
assert counts[:,0].tolist()==[137,29374,424062]
print("Final: rows maximum 5,6,7; columns nonpositive and after even-occupancy row test:",counts.tolist())
raw=b"".join(((i<<24)|v).to_bytes(5,"little") for i,v in live)
enc=base64.b85encode(zlib.compress(raw,9)).decode()
print("Survivor count",len(live),"compressed characters",len(enc))
if len(enc)<=18000:
    print("ALL_SURVIVORS_B85",enc)
else:
    from collections import Counter
    print("Largest survivor shapes:",Counter(tuple(sorted((v>>(3*j))&7 for j in range(8))) for _,v in live).most_common(15))
    print("First 12 (lex support index, little-endian octal row-size code):",live[:12])
tmp.cleanup()
```
