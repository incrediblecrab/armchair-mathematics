```python
import ctypes
import itertools
import math
import pathlib
import shutil
import subprocess
import tempfile
import numpy as np

# An edge stores its length t and the start residue required on the next
# edge, j = -(s*(a+b+2m)+b+m). Its own start residue indexes the list.
src = r"""
#include <array>
#include <cstdint>
#include <vector>
using U = unsigned __int128;
struct Edge { int j,t; uint32_t w,v; };
using Link = std::array<std::vector<Edge>,16>;
static Link full[16], last[16];
extern "C" void init() {
    unsigned C[16][16]={};
    for(int a=0;a<16;a++){
        C[a][0]=1;
        for(int b=1;b<=a;b++) C[a][b]=C[a-1][b-1]+C[a-1][b];
    }
    for(int s=0;s<16;s++) for(int a=0;a<16;a++)
    for(int b=0;b<16;b++) for(int m=0;m<=1;m++){
        int n=a+b+2*m, j=(16-((s*n+b+m)%16))%16, t=a+b+m;
        full[s][n%16].push_back({j,t,C[15][a]*C[15][b],0});
        if(a<=8 && b<=7)
            last[s][n%16].push_back({j,t,C[7][a]*C[7][b],C[8][a]*C[7][b]});
    }
}
extern "C" void triangle(int s0,int s1,int s2,uint64_t *out) {
    U f[2][79][16]={};
    for(int i=0;i<16;i++) for(auto &a:full[s0][i])
    for(auto &b:full[s1][a.j]){
        uint64_t ab=uint64_t(a.w)*b.w;
        for(auto &c:last[s2][b.j]){
            int h=(16+i-c.j)%16,t=a.t+b.t+c.t;
            f[0][t][h]+=U(ab)*c.w;
            f[1][t][h]+=U(ab)*c.v;
        }
    }
    for(int k=0;k<2;k++) for(int t=0;t<79;t++) for(int h=0;h<16;h++){
        int p=2*((k*79+t)*16+h);
        out[p]=uint64_t(f[k][t][h]);
        out[p+1]=uint64_t(f[k][t][h]>>64);
    }
}
"""
with tempfile.TemporaryDirectory() as td:
    path = pathlib.Path(td)
    (path/"tri.cpp").write_text(src)
    cc = shutil.which("c++") or shutil.which("g++") or shutil.which("clang++")
    subprocess.run([cc, "-O3", "-std=c++11", "-shared", "-fPIC",
                    str(path/"tri.cpp"), "-o", str(path/"tri.so")], check=True)
    lib = ctypes.CDLL(str(path/"tri.so"))
    lib.init.restype = lib.triangle.restype = None
    lib.triangle.argtypes = [ctypes.c_int]*3 + [np.ctypeslib.ndpointer(np.uint64, flags="C_CONTIGUOUS")]
    lib.init()
    raw = np.empty((2,79,16,2), dtype=np.uint64)
    def tables(word):
        lib.triangle(*word, raw)
        return raw[...,0].astype(object) + (1 << 64)*raw[...,1].astype(object)

    P = range(16)
    minima = np.full((2,79,16), 1 << 79, dtype=object)
    critical = {}
    for word in itertools.product(P, repeat=3):
        F = tables(word)
        assert tuple(F[:,0,0]) == (1,1) and not F[:,0,1:].any()
        np.minimum(minima, F, out=minima)
        for side,t in ((0,32),(0,48),(1,32),(1,48)):
            key = side,t
            pair = F[side,t,0],word
            if key not in critical or pair < critical[key]:
                critical[key] = pair

    def bands(values):
        return [(g[0],g[-1]) for _,group in itertools.groupby(enumerate(values),
                lambda p:p[1]-p[0]) for g in [[v for _,v in group]]]
    for side in range(2):
        print("side, lengths with all 16 heights for EVERY word:",
              side, bands([t for t in range(79) if min(minima[side,t]) > 0]))
    print("minimum F(t,0) and attaining word by (side,t):", critical)

    # Every summand uses separate lower bounds valid for ALL left/right
    # word pairs. Positive lower bounds strike translations simultaneously.
    def joined(L,R,d,z):
        return sum(L[t,(-d*w-(80-t)*z)%16] * R[80-t,w]
                   for t in range(2,78) for w in P)
    bounds = {(d,z):joined(*minima,d,z) for d in (4,8) for z in P}
    for d in (4,8):
        print("d, surviving z after common-support strikes, minimum indexed lower bound:",
              d,[z for z in P if not bounds[d,z]],min(bounds[d,z] for z in P))

    lw, rw = critical[0,32][1], critical[1,48][1]
    d,z = min(bounds, key=bounds.get)
    print("example exact N80 (left word,right word,d,z,count):",
          lw,rw,d,z,joined(tables(lw)[0],tables(rw)[1],d,z))

# Independent direct check of the two zero-height minima at a translation-
# independent split, with an explicit positive profile whenever one exists.
def direct(word, cap, length):
    edges = []
    for s,A,B in zip(word,(15,15,cap),(15,15,7)):
        by_start = [[] for _ in P]
        for a,b,m in itertools.product(range(A+1),range(B+1),range(2)):
            n = a+b+2*m
            by_start[n%16].append((s*n+b+m,a+b+m,(a,b,m),math.comb(A,a)*math.comb(B,b)))
        edges.append(by_start)
    total,example = 0,None
    for i in P:
        for x,t,p,u in edges[0][i]:
            for y,v,q,f in edges[1][-x%16]:
                for c,k,r,g in edges[2][-y%16]:
                    if (i+c)%16 == 0 and t+v+k == length:
                        total += u*f*g
                        if example is None:
                            example = (p,q,r)
    return total,example

for side,t,A in ((0,32,7),(1,48,8)):
    count,word = critical[side,t]
    exact,profile = direct(word,A,t)
    assert exact == count
    print("direct (word,length,count,profile):",word,t,exact,profile)
```
