```python
from collections import Counter
from ctypes import CDLL, POINTER, c_int
from itertools import combinations, combinations_with_replacement
from math import gcd
from pathlib import Path
from tempfile import TemporaryDirectory
from time import monotonic
import shutil
import subprocess

# Classify the positive-dimensional cases for c=8. Turn 14 handles
# maximum nonzero overlap <=4. At overlap >=5 a step graph has at
# most three path components (isolated points included).
def parts(n,k,cap,lo=1):
    if not k:
        if not n:
            yield ()
        return
    for a in range(lo,min(n//k,cap)+1):
        for p in parts(n-a,k-1,cap,a):
            yield (a,)+p

def templates():
    for q in (0,2,3,4,5,6,7,8):
        for cyc in (range(1,8//q+1) if q else (0,)):
            for u in range(4):
                for ps in parts(8-q*cyc,u,q-1 if q else 8):
                    lens = (q,)*cyc+ps
                    k = len(lens)-1+int(not q)
                    F,A = [],[[] for _ in range(k)]
                    for j,h in enumerate(lens):
                        for i in range(h):
                            F.append(i if q else 0)
                            for v in range(k):
                                A[v].append(i if not q and v==k-1 else int(j==v+1))
                    yield (q,cyc,ps),tuple(map(tuple,A)),q or 1,tuple(F)

P = list(combinations_with_replacement(range(8),2))
eqs = [(*p,*q) for p,q in combinations(P,2) if set(p).isdisjoint(q)]

def bez(a,b):
    if not b:
        return abs(a), (1 if a>=0 else -1), 0
    g,x,y = bez(b,a%b)
    return g,y,x-(a//b)*y

def ev(v,r):
    a,b,c,d = r
    return v[a]+v[b]-v[c]-v[d]

def cut(A,D,F,U,f):
    A,U = list(A),list(U)
    for j in range(1,len(A)):
        a,b = U[0],U[j]
        if b:
            g,x,y = bez(a,b)
            X,Y = A[0],A[j]
            A[0] = tuple(x*s+y*t for s,t in zip(X,Y))
            A[j] = tuple((-b//g)*s+(a//g)*t for s,t in zip(X,Y))
            U[0],U[j] = g,0
    g,X = U[0],A[0]
    if g<0:
        g,X = -g,tuple(-v for v in X)
    E = g*D
    for j in range(g):
        G = tuple((g*a+(j*D-f)*x)%E for a,x in zip(F,X))
        z = gcd(E,*G)
        yield tuple(A[1:]),E//z,tuple(v//z for v in G)

def linekey(v,D,F):
    # Quotient by translation, point relabeling, and free-parameter
    # changes. Pin one zero-slope offset and one positive-slope offset
    # to zero; explicitly include each of the k choices of parameter.
    opts = []
    for sign in (-1,1):
        V = [sign*x for x in v]
        lo = min(V)
        V = [x-lo for x in V]
        g = gcd(*V)
        assert g
        X = tuple(x//g for x in V)
        k = min(x for x in X if x)
        E = k*D
        for i in range(8):
            if X[i]:
                continue
            for b in range(8):
                if X[b]!=k:
                    continue
                for j in range(k):
                    u = j*D+F[i]-F[b]
                    H = tuple((k*(f-F[i])+u*x)%E for f,x in zip(F,X))
                    z = gcd(E,*H)
                    opts.append((tuple(sorted(zip(X,(h//z for h in H)))),E//z))
    coords,E = min(opts)
    return (tuple(x for x,f in coords),),E,tuple(f for x,f in coords)

native = r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <unordered_set>
using namespace std;
using U=uint64_t;
extern "C" int coarse(const int* d){
    U a[8][256],W[8]={};
    for(int j=0;j<8;++j){
        a[j][0]=0;
        for(int h=1;h<256;++h)a[j][h]=a[j][h&(h-1)]|(U(1)<<d[8*j+__builtin_ctz(h)]);
        W[j]=a[j][255];
    }
    int shifts[256]={}, k[256]={},cnt[9]={1},most[9]={};
    for(int h=1;h<256;++h){
        k[h]=__builtin_popcount(h);U H=a[__builtin_ctz(h)][h];
        for(int j=0;j<8;++j)if(!(H&~W[j]))shifts[h]|=1<<j;
        int r=__builtin_popcount(shifts[h]);
        if(r>=2){++cnt[k[h]];most[k[h]]=max(most[k[h]],r);}
    }
    for(int h=1;h<=8;++h)cnt[h]+=cnt[h-1];
    // All r root windows share the 2^k subholes of the root.
    int best=1;
    for(int h=1;h<256;++h){
        int r=__builtin_popcount(shifts[h]),z=k[h],sub=1<<z;
        if(r<2 || sub+r*(cnt[z]-sub)<=256)continue;
        unordered_set<U> union_;
        for(int jj=shifts[h];jj;jj&=jj-1){
            auto &v=a[__builtin_ctz(jj)];
            union_.insert(0);
            for(int y=1;y<256;++y)
                if(k[y]<=z && (shifts[y]&(shifts[y]-1)))union_.insert(v[y]);
        }
        best=max(best,(int)union_.size());
    }
    return best;
}
'''
seen,patterns,passes = set(),{},{}
stats = Counter()
arr = c_int*64

def visit(A,D,F):
    if not A:
        return
    dim = len(A)
    if dim==1:
        A,D,F = linekey(A[0],D,F)
    obj = (A,D,F)
    if obj in seen:
        return
    seen.add(obj)
    pts = list(zip(zip(*A),F))
    if len(set(pts))!=8:
        return
    stats[dim] += 1
    labels = {}
    dif = bytes(labels.setdefault((tuple(a-b for a,b in zip(x,y)),(f-h)%D),len(labels))
                for y,h in pts for x,f in pts)
    if dif not in patterns:
        patterns[dif] = coarse(arr(*dif))
    if patterns[dif]>256:
        passes[obj] = patterns[dif]
    if dim==1:
        return
    cuts = set()
    for r in eqs:
        U = tuple(ev(v,r) for v in A)
        if not any(U):
            continue
        f = ev(F,r)%D
        if next(x for x in U if x)<0:
            U,f = tuple(-x for x in U),(-f)%D
        cuts.add((U,f))
    for U,f in cuts:
        for B,E,G in cut(A,D,F,U,f):
            visit(B,E,G)

with TemporaryDirectory() as td:
    source,lib = Path(td)/"bound.cpp",Path(td)/"bound.so"
    source.write_text(native,encoding="ascii")
    cc = shutil.which("g++") or shutil.which("clang++")
    subprocess.run([cc,"-std=c++17","-O3","-shared","-fPIC",str(source),"-o",str(lib)],
                   check=True,timeout=25)
    so = CDLL(str(lib))
    coarse = so.coarse
    coarse.argtypes,coarse.restype = [POINTER(c_int)],c_int
    start = monotonic()
    for h,A,D,F in templates():
        visit(A,D,F)
        print("template",h,"distinct_cosets",dict(stats),"passing",len(passes),
              "elapsed",round(monotonic()-start,1),flush=True)

print("c8_positive_dim","labeled_pair_patterns",len(patterns),"distinct_cosets",dict(stats),
      "passing_dims",dict(Counter(len(A) for A,D,F in passes)),flush=True)
for (A,D,F),upper in sorted(passes.items()):
    print("PASS",A,D,F,upper,flush=True)
```
