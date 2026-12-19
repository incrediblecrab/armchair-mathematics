```python
from pathlib import Path
from itertools import product
from math import comb
import ctypes as ct
import shutil
import subprocess
import numpy as np

root = Path("harborth18_h8_fs3dovcq").resolve()
assert (root / "s0435.npz").is_file()
cpp = r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <map>
#include <vector>
using namespace std;
using P = array<int,8>;
using U = uint64_t;
struct Occ {
    P k;
    bool free3;
    array<U,35> covered;
};
static map<P,vector<Occ>> cache;
static int lb[19][8][8];
static int ds[] = {3,6,9,18};
static unsigned rot(unsigned a,int s,int d) {
    return ((a<<s)|(a>>(d-s))) & ((1u<<d)-1);
}
extern "C" int init() {
    for(int d:ds) for(int c=0;c<=7;++c) for(int k=0;k<=c;++k) lb[d][c][k]=d;
    for(unsigned m=1;m<(1u<<18);++m) {
        int c=__builtin_popcount(m);
        if(c>7) continue;
        for(int d:ds) {
            unsigned reach[8]={1};
            int n=0;
            for(int x=0;x<18;++x) if(m>>x&1) {
                for(int k=++n;k;--k) reach[k]|=rot(reach[k-1],x%d,d);
            }
            for(int k=0;k<=c;++k)
                lb[d][c][k]=min(lb[d][c][k],__builtin_popcount(reach[k]));
            if(d==3) {
                // Pick one row label b that works simultaneously at all eligible lengths.
                bool ok=false;
                for(int b=0;b<3;++b) {
                    bool works=true;
                    for(int k=2;k<c;k+=2) if(k!=6 && !(reach[k]>>(k*b%3)&1)) works=false;
                    ok|=works;
                }
                if(!ok) return -1;
            }
        }
    }
    return 0;
}
static void gen(const P& c,P& k,int i,int rem,vector<Occ>& out) {
    if(i<8) {
        for(int v=0;v<c[i] && v<=rem;v+=2) {
            k[i]=v;
            gen(c,k,i+1,rem-v,out);
        }
        return;
    }
    if(rem) return;
    bool free3=false;
    for(int d:ds) {
        int s=0;
        for(int j=0;j<8;++j) s+=lb[d][c[j]][k[j]]-1;
        if(d==3) free3=(s>=2);
        else if(s<d-1) return;
    }
    if(!free3 && find(k.begin(),k.end(),6)!=k.end()) return;
    Occ o{k,free3,{}};
    // Horizontal translation lets b[0]=0, since sum(k)=18.
    if(!free3) for(int t=0;t<2187;++t) {
        int z=t,s=0;
        for(int j=1;j<8;++j) {s+=k[j]*(z%3); z/=3;}
        if(s%3==0) o.covered[t/64]|=U(1)<<(t%64);
    }
    out.push_back(o);
}
static bool eliminate(const P& c,const P& h) {
    auto iter=cache.find(c);
    if(iter==cache.end()) {
        vector<Occ> v; P k{};
        gen(c,k,0,18,v);
        stable_sort(v.begin(),v.end(),[](const Occ&a,const Occ&b){return a.free3>b.free3;});
        iter=cache.emplace(c,move(v)).first;
    }
    array<U,35> missing;
    missing.fill(~U(0));
    missing.back()=(U(1)<<(2187%64))-1;
    for(const Occ& o:iter->second) {
        int s=0;
        for(int j=0;j<8;++j) s+=o.k[j]*h[j];
        if(s%18) continue;
        if(o.free3) return true;
        U any=0;
        for(int j=0;j<35;++j) any|=(missing[j]&=~o.covered[j]);
        if(!any) return true;
    }
    return false;
}
extern "C" void run(int n,const uint8_t* hc,const uint8_t* cs,uint8_t* keep) {
    for(int i=0;i<n;++i) {
        P p{0,1,2,3,4,5,6,7},h,c;
        auto a=cs+8*i;
        stable_sort(p.begin(),p.end(),[&](int x,int y){return a[x]>a[y];});
        for(int j=0;j<8;++j) {h[j]=hc[p[j]];c[j]=a[p[j]];}
        keep[i]=!eliminate(c,h);
    }
}
'''
compiler = shutil.which("g++") or shutil.which("clang++")
assert compiler
(root/"even.cpp").write_text(cpp)
subprocess.run([compiler,"-std=c++17","-O3","-shared","-fPIC",str(root/"even.cpp"),
                "-o",str(root/"even.so")], check=True)
lib = ct.CDLL(str(root/"even.so"))
p8 = np.ctypeslib.ndpointer(np.uint8,flags="C_CONTIGUOUS")
lib.run.argtypes = [ct.c_int,p8,p8,p8]
assert lib.init()==0
counts = np.zeros((3,2),dtype=np.int64)
for fn in sorted(root.glob("s[0-9][0-9][0-9][0-9].npz")):
    with np.load(fn) as z:
        h = np.ascontiguousarray(z["h"],dtype=np.uint8)
        c = np.ascontiguousarray(z["c"])
        s = z["s"]
    keep = np.empty(len(c),dtype=np.uint8)
    lib.run(len(c),h,c,keep)
    idx = np.flatnonzero(keep)
    for j in range(3):
        at = c.max(axis=1)==5+j
        counts[j] += (at.sum(),at[idx].sum())
    np.save(root/("e"+fn.stem[1:]+".npy"),idx.astype(np.int32))
print("Even-occupancy Kneser/row-label test. Rows max 5,6,7; columns input and still live:")
print(counts)
print("Safe criterion: all nonzero k even and partial. At stabilizer index 2 the sumset contains 0 mod 2 (all active rows parity-pure or a mixed row gives both parities). At index 3 use the verified common labels or force fullness. Indices 6,9,18 excluded by Kneser's bound with exact minimum projected restricted-sumset sizes.")
```
