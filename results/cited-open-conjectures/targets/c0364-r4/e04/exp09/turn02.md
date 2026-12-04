```python
from pathlib import Path
from ctypes.util import find_library
from shutil import which
import subprocess, sys

root = Path("/tmp/ktt-hilbert-c1j9y9ck")
sys.path.insert(0, str(root))
import rank6 as h

print("Exact polyhedral backends:", {k: find_library(k) for k in ("normaliz","4ti2","isl","cddgmp")}, flush=True)

cpp = r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <vector>
#include <cstring>
using namespace std;
struct Search {
    int l[6], u[6], width[6], suffix[7]{}, used[6]{}, a[6][6]{}, lim;
    vector<array<uint8_t,10>>& out;

    void visit(int r) {
        if (lim && (int)out.size()>=lim) return;
        int hi[6],lo[6],cap[6],hs=0,ls=0;
        int c=r ? l[r-1]-l[r] : width[0];
        for(int s=0;s<=r;++s) {
            hi[s]=min(u[s]-used[s],s ? used[s-1]-used[s] : width[r]);
            lo[s]=max(0,u[s]-used[s]-suffix[r+1]);
            if(hi[s]<lo[s]) return;
            hs+=hi[s]; ls+=lo[s]; cap[s]=c;
            if(r) c+=a[r-1][s];
        }
        if(ls<=width[r] && width[r]<=hs)
            fill(r,0,width[r],hs,ls,hi,lo,cap);
    }
    void fill(int r,int s,int left,int hs,int ls,const int*hi,const int*lo,const int*cap) {
        if (lim && (int)out.size()>=lim) return;
        if(s>r) {
            if(r==5) {
                array<uint8_t,10> t;
                int k=0;
                for(int i=1;i<=4;++i)
                    for(int j=0;j<i;++j) t[k++]=a[i][j];
                out.push_back(t);
            } else {
                for(int j=0;j<=r;++j) used[j]+=a[r][j];
                visit(r+1);
                for(int j=0;j<=r;++j) used[j]-=a[r][j];
            }
            return;
        }
        hs-=hi[s]; ls-=lo[s];
        int bot=max(lo[s],left-hs),top=min({hi[s],left-ls,cap[s]-width[r]+left});
        for(int x=bot;x<=top;++x) {
            a[r][s]=x;
            fill(r,s+1,left-x,hs,ls,hi,lo,cap);
        }
    }
};
static vector<array<uint8_t,10>> res;
extern "C" size_t enumerate_lr(const uint8_t* b,int q,int limit,const void** p) {
    res.clear(); Search z{{},{},{},{},{},{},limit,res};
    for(int i=5;i>=0;--i) {
        z.l[i]=q*b[i]; z.u[i]=q*b[6+i]; z.width[i]=q*(b[12+i]-b[i]);
        z.suffix[i]=z.suffix[i+1]+z.width[i];
    }
    z.visit(0); *p=res.data(); return res.size();
}
'''
compiler = which("c++") or which("g++") or which("clang++")
if compiler:
    (root/"lr.cpp").write_text(cpp)
    subprocess.run([compiler,"-std=c++17","-O3","-shared","-fPIC",str(root/"lr.cpp"),"-o",str(root/"lr.so")],check=True)
fast = r'''
import ctypes as C
from pathlib import Path
import rank6 as h
lib=C.CDLL(str(Path(__file__).with_name("lr.so")))
f=lib.enumerate_lr
f.argtypes=[C.c_char_p,C.c_int,C.c_int,C.POINTER(C.c_void_p)]
f.restype=C.c_size_t
def fiber(b,q,limit=0):
    assert q*b[2][0]<256
    p=C.c_void_p()
    n=f(bytes(b[0]+b[1]+b[2]),q,limit,C.byref(p))
    buf=C.string_at(p,10*n) if n else b""
    return tuple(int.from_bytes(buf[i:i+10],"little") for i in range(0,len(buf),10))
def unpack(x):
    return tuple(x.to_bytes(10,"little"))
def compact(x):
    a=original_unpack(x)
    return int.from_bytes(bytes(a[i][j] for i in range(1,5) for j in range(i)),"little")
original_fiber=h.fiber
original_unpack=h.unpack
'''
if compiler:
    (root/"fast6.py").write_text(fast)
    import fast6 as f
    import random
    rng=random.Random(63202)
    # Compare complete coordinate sets, not just counts.
    P = h.partitions(4)
    for it in range(500):
        v=rng.choice(P)
        sub=[p for p in P if p[-1]==0 and all(x<=y for x,y in zip(p,v))]
        l=rng.choice(sub)
        us=[u for u in sub if sum(u)==sum(v)-sum(l)]
        if not us: continue
        b=l,rng.choice(us),v
        q=rng.randrange(1,5)
        assert sorted(f.fiber(b,q)) == sorted(f.compact(x) for x in h.fiber(b,q))
    h.fiber=f.fiber
    h.unpack=f.unpack
    print("Compressed coordinates: a[r,s] for 2<=r<=5, 1<=s<r, row-major.",flush=True)
for q in range(3,11):
    h.run(W=3,q=q)
h.run(W=5,q=2)
```
