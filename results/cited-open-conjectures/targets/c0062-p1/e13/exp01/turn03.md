```python
from pathlib import Path
from tempfile import TemporaryDirectory
from functools import cache
from collections import Counter
from math import comb
from time import monotonic
import ctypes as ct
import shutil
import subprocess
import numpy as np

archive = Path("fourrow15-i5a4h5a6")
groups = sorted(archive.glob("group*.npz"))
assert len(groups) == 8, ("missing numerator archive", archive, len(groups))

@cache
def parts(n, cap=15):
    if not n:
        return ((),)
    return tuple((a,)+b for a in range(min(n,cap),0,-1) for b in parts(n-a,a))

U = parts(15)
source = r"""
#include <algorithm>
#include <cstdint>
#include <vector>
using u128 = unsigned __int128;
struct Z { u128 lo,hi; };
static Z add(Z a,Z b) {
    u128 s=a.lo+b.lo;
    return {s,a.hi+b.hi+(s<a.lo)};
}
static Z sub(Z a,Z b) {
    return {a.lo-b.lo,a.hi-b.hi-(a.lo<b.lo)};
}
static int sign(Z a) {
    return (a.hi>>127) ? -1 : (a.lo || a.hi);
}
struct Term {int i,j; Z v;};

// stats: finite divisions, finite positive coefficients, finite internal gaps,
// fixed-s Newton (+,0,-), two-variable Newton (+,0,-).
extern "C" int check(const int32_t *a,int N,int M,int64_t *stats,int32_t *where) {
    const int H=N+1, slab=H*M;
    std::vector<Term> terms;
    for(int i=0;i<=N;i++) for(int j=0;j<=M;j++) {
        int32_t c=a[i*(M+1)+j];
        if(c) terms.push_back({i,j,{(u128)(__int128)c,c<0?~(u128)0:(u128)0}});
    }
    std::vector<Z> v((M+15)*N+M+1), f(15*slab), g(15*15*H);
    for(int k=1;k<=M+15;k++) {
        int top=k*N+M;
        std::fill_n(v.begin(),top+1,Z{0,0});
        for(const Term &t:terms) {
            int d=k*t.i+t.j;
            v[d]=add(v[d],t.v);
        }
        for(int r=0;r<15;r++) {
            Z z{0,0};
            for(int d=0;d<=top;d++) v[d]=z=add(z,v[d]);
            if(sign(z)) {where[0]=k; where[1]=r+1; return 1;}
            --top;
        }
        if(v[top].lo!=1 || v[top].hi!=0) {where[0]=k; return 2;}
        bool started=false;
        for(int d=0;d<=top;d++) {
            int s=sign(v[d]);
            if(s<0) {where[0]=k; where[1]=d; return 3;}
            if(k<=M) {
                if(s) {++stats[1]; started=true;}
                else if(started) ++stats[2];
            }
        }
        if(k<=M) {++stats[0]; continue;}
        int e=k-M-1;
        for(int h=0;h<H;h++) {
            for(int s=0;s<M;s++) {
                int d=h*k+s;
                if(d<=top) f[e*slab+h*M+s]=v[d];
            }
            for(int x=0;x<=e;x++) {
                int y=e-x, d=h*k+M+x;
                if(d<=top) g[(x*15+y)*H+h]=v[d];
            }
        }
    }

    // f(e,h,s) for k=M+1+e: turn axis e into Newton coefficients.
    for(int r=1;r<=14;r++) for(int e=14;e>=r;e--)
        for(int j=0;j<slab;j++)
            f[e*slab+j]=sub(f[e*slab+j],f[(e-1)*slab+j]);
    for(int e=0;e<15;e++) for(int h=0;h<H;h++) for(int s=0;s<M;s++) {
        int z=sign(f[e*slab+h*M+s]);
        ++stats[4-z];
        if(z<0 && where[2]==0) {
            where[2]=1; where[3]=h; where[4]=s; where[5]=e;
        }
    }

    // g(x,y,h) for s=M+x, k=M+1+x+y. Only x+y<=14 is needed.
    for(int x=0;x<15;x++) for(int r=1;r<=14-x;r++)
        for(int y=14-x;y>=r;y--) for(int h=0;h<H;h++) {
            int i=(15*x+y)*H+h;
            g[i]=sub(g[i],g[i-H]);
        }
    for(int y=0;y<15;y++) for(int r=1;r<=14-y;r++)
        for(int x=14-y;x>=r;x--) for(int h=0;h<H;h++) {
            int i=(15*x+y)*H+h;
            g[i]=sub(g[i],g[i-15*H]);
        }
    for(int x=0;x<15;x++) for(int y=0;x+y<15;y++) for(int h=0;h<H;h++) {
        int z=sign(g[(15*x+y)*H+h]);
        ++stats[7-z];
        if(z<0 && where[2]==0) {
            where[2]=2; where[3]=h; where[4]=x; where[5]=y;
        }
    }
    return 0;
}
"""

def exact_coefficient(b,k,d):
    return sum(int(b[i,j])*comb(d-k*int(i)-int(j)+14,14)
               for i,j in zip(*np.nonzero(b)) if k*int(i)+int(j)<=d)

def run(check):
    totals={h:Counter() for h in (1,2,3)}
    labels=("finite_divisions","positive_coefficients","internal_gaps",
            "fixed_positive","fixed_zero","fixed_negative",
            "mixed_positive","mixed_zero","mixed_negative")
    seen=set()
    worst=0
    start=monotonic()
    for path in groups:
        with np.load(path,allow_pickle=False) as data:
            for name in data.files:
                i,j=map(int,name.split("_"))
                assert (i,j) not in seen
                seen.add((i,j))
                p,u=U[i],U[j]
                b=np.ascontiguousarray(data[name],dtype=np.int32)
                N,M=(s-1 for s in b.shape)
                assert N==sum(x*(x-1)//2 for x in p)
                assert M==15+sum(r*x for r,x in enumerate(u))
                # After r prefix sums, each coefficient is bounded by the l1
                # numerator norm times binom(d+r-1,r-1). A difference of
                # total order 14 introduces at most another factor 2^14.
                bound=(int(np.abs(b.astype(np.int64)).sum()) *
                       comb((M+15)*N+M+14,14) << 14)
                worst=max(worst,bound.bit_length())
                assert bound < (1<<255)
                stats=np.zeros(9,dtype=np.int64)
                where=np.zeros(6,dtype=np.int32)
                code=check(b.ctypes.data,N,M,stats.ctypes.data,where.ctypes.data)
                if code==3:
                    k,d=map(int,where[:2])
                    print("CANDIDATE requiring independent verification",p,u,k,d,
                          exact_coefficient(b,k,d),flush=True)
                    return
                assert code==0,(code,p,u,where.tolist())
                s=totals[p[-1]]
                if where[2] and not s["uncertified_entries"]:
                    print("first negative Newton difference (not a witness)",p,u,
                          where[2:].tolist(),flush=True)
                s["uncertified_entries"]+=int(bool(where[2]))
                s["entries"]+=1
                s.update(dict(zip(labels,map(int,stats))))
        print(path.name,"processed",len(seen),"elapsed",round(monotonic()-start,1),
              "seconds",flush=True)
    assert len(seen)==3071
    print("by fourth part", {h:dict(s) for h,s in totals.items()},flush=True)
    print("total",dict(sum(totals.values(),Counter())),"largest certified arithmetic bound",
          worst,"bits",flush=True)

with TemporaryDirectory(prefix="newton15-",dir=".") as tmp:
    root=Path(tmp).resolve()
    src=root/"check.cpp"
    lib=root/"check.so"
    src.write_text(source)
    compiler=shutil.which("c++") or shutil.which("g++") or shutil.which("clang++")
    assert compiler, "no C++ compiler for the fixed-width exact arithmetic kernel"
    subprocess.run([compiler,"-O3","-std=c++14","-shared","-fPIC",str(src),
                    "-o",str(lib)],check=True)
    kernel=ct.CDLL(str(lib)).check
    kernel.argtypes=[ct.c_void_p,ct.c_int,ct.c_int,ct.c_void_p,ct.c_void_p]
    kernel.restype=ct.c_int
    run(kernel)
```
