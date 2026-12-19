```python
import ctypes as ct
import math
import shutil
import subprocess
import tempfile
import time
from fractions import Fraction
from pathlib import Path

import numpy as np

start = time.monotonic()
N, top, half, R = 13, 8191, 4096, 91
D = math.lcm(*range(1, R + 1))
parts = [tuple(k for k in range(N, 0, -1) if m & (1 << (k-1)))
         for m in range(top+1)]
rows = np.array([p + (0,)*(N-len(p)) for p in parts], dtype=np.int16)
rank = np.ascontiguousarray(rows.sum(axis=1), dtype=np.int32)
order = np.argsort(rank, kind="stable").astype(np.int32)
groups = [[] for _ in range(R)]
up = [[] for _ in parts]
for m, p in enumerate(parts):
    for i, k in enumerate(p + (0,)):
        if k == N or (i and k+1 >= p[i-1]):
            continue
        v = m + ((1 << (k-1)) if k else 1)
        # Cell (i,i+k), zero-based, in row-major order.
        lab = i*N - i*(i-1)//2 + k
        groups[lab].append((m, v))
        up[m].append(v)

# A linear extension orders the newly added cells. Sweeping the covers
# in cell order counts each weak inclusion once, in its unique sorted order.
def chain_vector(a, b):
    d = int(rank[b]-rank[a])
    inside = np.all((rows[a] <= rows) & (rows <= rows[b]), axis=1)
    ids = np.flatnonzero(inside).tolist()
    edges = [(u,v) for g in groups for u,v in g if inside[u] and inside[v]]
    x = [0]*(top+1)
    x[a] = 1
    counts = []
    for _ in range(d):
        y = x.copy()
        for u,v in edges:
            y[v] += y[u]
        for v in ids:
            y[v] -= x[v]
        counts.append(y[b])
        x = y
    return counts

weights = [0] + [(-1)**(j-1)*(D//j) for j in range(1,R+1)]
full = chain_vector(0, top)
check = Fraction(sum(w*c for w,c in zip(weights[1:],full)), D)
assert check == Fraction(1024,16900975)
print("D", D, "staircase slope", check, "C1,C2,C91", full[0], full[1], full[-1], flush=True)

# Number of saturated refinements from each possible source to the top.
extensions = [0]*(top+1)
extensions[top] = 1
for u in range(top-1,-1,-1):
    extensions[u] = sum(extensions[v] for v in up[u])
assert extensions[0] == full[-1]

# Horner evaluation of sum_j w_j (Z-I)^j, with no multiplications in
# the inner loop. After step j there are j-1 remaining proper inclusions,
# so endpoints above absolute rank R-j+1 cannot contribute.
src = r'''
#include <cstdint>
#include <cstring>
#include <vector>
#include <algorithm>
using word=uint64_t;
struct Edge {int u,v;};
template<int K> struct U {word a[K];};
template<int K> inline void add(U<K>& a,const U<K>& b) {
    unsigned __int128 c=0;
    for(int k=0;k<K;k++) {
        c=(unsigned __int128)a.a[k]+b.a[k]+(word)c;
        a.a[k]=(word)c; c>>=64;
    }
}
template<int K> inline void sub(U<K>& a,const U<K>& b) {
    word c=0;
    for(int k=0;k<K;k++) {
        word x=a.a[k], y=b.a[k], z=x-y;
        a.a[k]=z-c; c=(x<y)|(z<c);
    }
}
template<int K> void run(const int* ids,int n,const int* rank,const int* edges,
                        int ne,const word* w,word* out) {
    int index[8192], end[92]={}, lim[92][91]={};
    std::fill(index,index+8192,-1);
    for(int i=0;i<n;i++) {index[ids[i]]=i; end[rank[ids[i]]]++;}
    std::vector<Edge> g[91];
    for(int i=0;i<ne;i++) {
        int u=edges[3*i],v=edges[3*i+1],lab=edges[3*i+2];
        if(index[u]<0) continue;
        g[lab].push_back({index[u],index[v]});
        lim[rank[v]][lab]++;
    }
    for(int r=1;r<=91;r++) {
        end[r]+=end[r-1];
        for(int l=0;l<91;l++) lim[r][l]+=lim[r-1][l];
    }
    std::vector<U<K>> f(n), old(n);
    for(int j=91-rank[ids[0]];j>=1;j--) {
        int r=92-j, t=end[r];
        std::memcpy(&f[0],w+j*K,sizeof(U<K>));
        std::memcpy(old.data(),f.data(),t*sizeof(U<K>));
        for(int l=0;l<91;l++) {
            const Edge* p=g[l].data();
            for(int i=0;i<lim[r][l];i++) add(f[p[i].v],f[p[i].u]);
        }
        for(int i=0;i<t;i++) sub(f[i],old[i]);
    }
    std::memcpy(out,f.data(),n*sizeof(U<K>));
}
extern "C" int sweep(int k,const int* ids,int n,const int* rank,const int* edges,
                    int ne,const word* w,word* out) {
#define CASE(K) case K: run<K>(ids,n,rank,edges,ne,w,out);return 0;
    switch(k) { CASE(1) CASE(2) CASE(3) CASE(4) CASE(5) CASE(6)
                CASE(7) CASE(8) CASE(9) CASE(10) CASE(11) CASE(12) }
    return -1;
}
'''
edges = np.array([(u,v,l) for l,g in enumerate(groups)
                  for u,v in sorted(g,key=lambda e: int(rank[e[1]]))], dtype=np.int32)
def ptr(x):
    return ct.c_void_p(x.ctypes.data)

def independent_fillings(a,b):
    # Inclusion-exclusion over maximal cells bearing the largest label.
    # This uses actual row/column coordinates, not the zeta sweep.
    def diagram(p):
        return frozenset((i,i+k) for i,r in enumerate(p) for k in range(r))
    inner, outer = diagram(parts[a]), diagram(parts[b])
    shapes = sorted((diagram(p)-inner for p in parts
                     if inner <= diagram(p) <= outer), key=len)
    index = {s:i for i,s in enumerate(shapes)}
    pred = []
    for s in shapes:
        maximal = [v for v in s if (v[0]+1,v[1]) not in s and (v[0],v[1]+1) not in s]
        subs = [(s,1)]
        for cell in maximal:
            subs += [(ss-{cell},-sign) for ss,sign in subs]
        pred.append([(index[ss],-sign) for ss,sign in subs[1:]])
    f = [1] + [0]*(len(shapes)-1)
    vals = [0]
    for _ in range(len(outer-inner)):
        for i,pp in enumerate(pred):
            f[i] += sum(sign*f[k] for k,sign in pp)
        vals.append(f[-1])
    c = []
    diff = vals
    while len(diff)>1:
        diff = [y-x for x,y in zip(diff,diff[1:])]
        c.append(diff[0])
    return vals,c

with tempfile.TemporaryDirectory() as td:
    libpath = Path(td)/"sweep.so"
    compiler = shutil.which("c++") or shutil.which("g++") or shutil.which("clang++")
    if compiler is None:
        print("No native compiler; use packed Python integer sweep next turn.", flush=True)
    else:
        subprocess.run([compiler,"-O3","-std=c++17","-shared","-fPIC","-x","c++","-","-o",str(libpath)],
                       input=src,text=True,check=True)
        sweep = ct.CDLL(str(libpath)).sweep
        P,I = ct.c_void_p,ct.c_int
        sweep.argtypes = [I,P,I,P,P,I,P,P]
        sweep.restype = I
        ww = {}
        # Change lo only to resume a time-limited run.
        lo = 0
        counts = [0]*6  # disconnected -/0/+, connected -/0/+
        least = None
        ties = 0
        arg = None
        for a in range(lo,half):
            h = R-int(rank[a])
            # Every proper chain refines to a saturated chain and a choice
            # of cuts. Thus sum C_j <= extensions[a]*2^(h-1), even for a
            # smaller endpoint (append a fixed saturated tail to each refinement).
            bound = D*extensions[a]*(1 << (h-1))
            k = (bound.bit_length()+1+63)//64
            if k not in ww:
                mod = 1 << (64*k)
                ww[k] = np.frombuffer(b"".join((w%mod).to_bytes(8*k,"little")
                                              for w in weights),dtype="<u8").copy()
            valid = np.all(rows[a] <= rows,axis=1)
            ids = order[valid[order]]
            out = np.empty((len(ids),k),dtype="<u8")
            assert sweep(k,ptr(ids),len(ids),ptr(rank),ptr(edges),len(edges),ptr(ww[k]),ptr(out)) == 0
            keep = ids>=half
            targets = ids[keep]
            raw = out[keep].tobytes()
            lens = rows[targets,1:]
            # A nonempty lower row fails to meet its predecessor precisely
            # when its length is strictly smaller than the preceding inner part.
            conn = (~np.any((lens>rows[a,1:]) & (lens<rows[a,:-1]),axis=1)).tolist()
            step = 8*k
            for i,(b,connected) in enumerate(zip(targets.tolist(),conn)):
                s = int.from_bytes(raw[i*step:(i+1)*step],"little",signed=True)
                counts[3*connected + (s>0)-(s<0)+1] += 1
                if a==0 and b==top:
                    assert s == check*D
                if not connected:
                    assert s==0,(a,b,s)
                if s<0:
                    c = chain_vector(a,b)
                    vals,c2 = independent_fillings(a,b)
                    assert c == c2 and s == sum(w*z for w,z in zip(weights[1:],c))
                    print("NEGATIVE",parts[b],parts[a],"S",s,"slope",Fraction(s,D),
                          "C",c,"Omega(0..d)",vals,flush=True)
                if s>0:
                    if least is None or s<least:
                        least,ties,arg = s,1,(parts[b],parts[a])
                    elif s==least:
                        ties += 1
            if a==half-1 or time.monotonic()-start>252:
                print("source masks [lo,hi)",lo,a+1,"counts",counts,
                      "minimum",Fraction(least,D),"ties",ties,"at",arg,
                      "seconds",round(time.monotonic()-start,2),flush=True)
                break
```
