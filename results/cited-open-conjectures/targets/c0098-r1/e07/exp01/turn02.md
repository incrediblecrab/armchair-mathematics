```python
from collections import Counter
from ctypes import CDLL, c_int, c_uint32
from itertools import combinations
from math import gcd
from pathlib import Path
from shutil import which
from subprocess import run
from tempfile import TemporaryDirectory
import numpy as np

def budgets(p, k):
    def visit(D, lo, left):
        if len(D) >= 2:
            yield D
        for d in range(lo, left + 1):
            yield from visit(D + (d,), d, left - d)
    yield from visit((), k, p - 1)

def first_screens(k):
    counts = Counter()
    survivors = {}
    for D in budgets(29, k):
        counts["all"] += 1
        r = len(D)
        E = 28 - sum(D)
        cross = [28-d-max(D[:i]+D[i+1:]) for i,d in enumerate(D)]
        if sum(cross) < 29-k:
            continue
        counts["cross"] += 1
        fiber = [min(k, d-k+1) for d in D]
        diag = [gcd(28,k-1) if d == k else 29 for d in D]
        old = [min(b,(E+r-2)*f,c) for b,f,c in zip(cross,fiber,diag)]
        if min(old) < 1 or sum(old) < 29-k:
            continue
        counts["old"] += 1
        # Fix ONE source point in another section. All its mixed directions
        # to this target section are distinct. At most r-2 target heights
        # can land in other occupied planes, with at most f points apiece.
        # All other target points consume separate units of E, not E*f.
        ns = tuple(min(b,E+(r-2)*f) for b,f in zip(old,fiber))
        if min(ns) >= 1 and sum(ns) >= 29-k:
            counts["one_source"] += 1
            survivors[D] = ns
    return counts, survivors

initial = {}
for k in range(3,8):
    counts, initial[k] = first_screens(k)
    print("p29 preliminary", k, dict(counts), flush=True)

def axes(p, k):
    inv = [0] + [pow(x,-1,p) for x in range(1,p)]
    seen = set()
    for tail in combinations(range(2,p),k-2):
        A = (0,1) + tail
        m = sum(1 << x for x in A)
        if m in seen:
            continue
        for a in A:
            for b in A:
                if a != b:
                    t = inv[(b-a) % p]
                    seen.add(sum(1 << ((t*(x-a)) % p) for x in A))
        yield m

# Direct point-subset DFS, independent of the slope-orbit algorithm in turn 1.
# An axis-fixing shear and transverse scaling put a marked point at (0,1).
src = r"""
#include <algorithm>
#include <cstdint>
using U = uint32_t;
struct Cand { int i; U need; };
static int p,N,K,lim,best,sel[820];
static U H,base[820],toaxis[820][30];
static unsigned char sl[820][820];
static Cand level[820][820];

extern "C" void init(int prime) {
    p=prime; N=p*(p-1); H=U(1)<<p;
    int iv[30]={};
    for(int a=1;a<p;++a)
        for(int b=1;b<p;++b) if(a*b%p==1) iv[a]=b;
    for(int i=0;i<N;++i){
        int x=i%p, y=1+i/p;
        for(int a=0;a<p;++a)
            toaxis[i][a]=U(1)<<((x-a+p)*iv[y]%p);
        for(int j=0;j<i;++j){
            int z=1+j/p;
            sl[i][j]=sl[j][i]=(y==z ? p : (x-j%p+p)*iv[(y-z+p)%p]%p);
        }
    }
}

static void search(int m,int n,U used) {
    best=std::max(best,m);
    const Cand *v=level[m];
    for(int s=0; s<n && m+n-s>best; ++s){
        int i=v[s].i;
        U next=used|v[s].need;
        best=std::max(best,m+1);
        if(m+n-s<=best) break;
        // Mark every newly saturated line through i. A nonhorizontal
        // line contributes one old axis point exactly for slopes in base[i].
        U full=(K==2 ? base[i] : 0);
        unsigned char cnt[30]={};
        for(int j=0;j<m;++j){
            int h=sl[i][sel[j]];
            U bit=U(1)<<h;
            if(++cnt[h]+int(bool(base[i]&bit))>=K-1) full|=bit;
        }
        int nn=0;
        Cand *w=level[m+1];
        for(int t=s+1;t<n;++t){
            int j=v[t].i;
            U bit=U(1)<<sl[i][j];
            if(full&bit) continue;
            U need=v[t].need|bit;
            if(__builtin_popcount(next|need)<=lim) w[nn++]={j,need};
        }
        if(m+1+nn>best){
            sel[m]=i;
            search(m+1,nn,next);
        }
    }
}

extern "C" int cap(int k,int d,U A){
    K=k; lim=d+1; best=1; sel[0]=0;
    for(int i=0;i<N;++i){
        U b=0;
        for(U a=A;a;a&=a-1) b|=toaxis[i][__builtin_ctz(a)];
        base[i]=b;
    }
    U used=base[0]|H;  // Horizontal is free; count it once in the limit.
    int n=0;
    for(int i=1;i<N;++i){
        U bit=U(1)<<sl[0][i];
        if(K==2 && (base[0]&bit)) continue;
        U need=base[i]|bit;
        if(__builtin_popcount(used|need)<=lim) level[1][n++]={i,need};
    }
    search(1,n,used);
    return best;
}
"""

with TemporaryDirectory() as tmp:
    cc = next((which(c) for c in ("c++","g++","clang++") if which(c)), None)
    if not cc:
        print("No C++ compiler; only the preliminary screens above were run.")
    else:
        libpath = str(Path(tmp)/"sections.so")
        run([cc,"-std=c++17","-O3","-shared","-fPIC","-x","c++","-","-o",libpath],
            input=src, text=True, check=True)
        lib = CDLL(libpath)
        lib.init.argtypes = [c_int]
        lib.init.restype = None
        lib.cap.argtypes = [c_int,c_int,c_uint32]
        lib.cap.restype = c_int

        lib.init(23)
        expected = {2:(1,2,2,4,4,6),3:(2,2,4,4,6),4:(1,2,3,5),
                    5:(2,2,4),6:(1,2),7:(2,)}
        for k,row in expected.items():
            As = list(axes(23,k))
            got = tuple(max(lib.cap(k,d,a) for a in As) for d in range(k,8))
            print("p23 direct DFS", k, got, flush=True)
            assert got == row, (k,got,row)

        lib.init(29)
        for k in range(3,8):
            As = list(axes(29,k))
            target = 29-k
            # One bit per affine orbit of A. Each budget must retain the
            # SAME axis throughout; no independent axis changes per section.
            live = {D:np.ones(len(As),dtype=bool) for D in initial[k]}
            caps = {}
            print("p29 start", k, "axis orbits", len(As), flush=True)
            for d in range(k,10):
                affected = [D for D in live if any(
                    h==d and n>1 for h,n in zip(D,initial[k][D]))]
                if not affected:
                    continue
                relevant = np.logical_or.reduce([live[D] for D in affected])
                col = np.full(len(As),29,dtype=np.int16)
                for j in np.flatnonzero(relevant):
                    col[j] = lib.cap(k,d,As[j])
                caps[d] = col
                for D in affected:
                    ns = initial[k][D]
                    upper = np.zeros(len(As),dtype=np.int16)
                    for h,n in zip(D,ns):
                        upper += np.minimum(caps[h],n) if h in caps else n
                    live[D] &= upper >= target
                    if not live[D].any():
                        del live[D]
                hist = Counter(map(int,col[relevant]))
                print("p29",k,"d",d,"capacity histogram on needed axes",
                      dict(sorted(hist.items())),"budgets left",len(live),
                      "budget-axis pairs",sum(int(v.sum()) for v in live.values()),
                      flush=True)
                if not live:
                    break
            print("p29 residual",k,"by r",dict(Counter(map(len,live))),
                  "first 40 (D, upper populations, axis count)",
                  [(D,initial[k][D],int(live[D].sum())) for D in sorted(live)[:40]],
                  flush=True)
```
