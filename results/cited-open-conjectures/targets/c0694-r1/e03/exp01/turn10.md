```python
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, permutations, product
from math import comb, factorial, prod
from pathlib import Path
import ctypes
import shutil
import subprocess
import tempfile
import numpy as np

# Test full-system feasibility at all powers of 5, including the unresolved
# (4,2) branch. First construct a global signed base point over Z_(5).
# Then interpolate the pins and exclusions with integral kernel functions.
I = bytes(range(16))
T = tuple(combinations(range(16), 2))

def parts(n, cap=16):
    if not n:
        yield ()
    for j in range(min(n, cap), 0, -1):
        for q in parts(n-j, j):
            yield (j,)+q

shapes = [q for q in parts(16)
          if sum(comb(a,2) for a in q) == sum(i*a for i,a in enumerate(q))]
print("balanced Ferrers shapes:", shapes, flush=True)

# [X^C](det X)^4, encoding the 16 entries of C in base 8.
det = []
for pi in permutations(range(4)):
    code = sum(1 << (3*(4*i+j)) for i,j in enumerate(pi))
    sign = (-1)**sum(a>b for i,a in enumerate(pi) for b in pi[i+1:])
    det.append((code,sign))
coef = {0:1}
for _ in range(4):
    new = Counter()
    for a,h in coef.items():
        for b,z in det:
            new[a+b] += h*z
    coef = new

@lru_cache(None)
def kval(code):
    return coef.get(code,0)*prod(factorial((code>>(3*i))&7) for i in range(16))

def k_of(g):
    return kval(sum(1 << (3*(4*(i//4)+g[i]//4)) for i in range(16)))

def swap(g,i,j):
    a=bytearray(g)
    a[i],a[j]=a[j],a[i]
    return bytes(a)

# For a tableau, a column must contain precisely its prescribed image-row
# labels. On valid permutations take the product of column signs, else zero.
# This is a global integer T-kernel function: at valid words the same-row
# swaps cancel the within-column swaps by the balanced-shape identity.
# At invalid words a repeated row label in a column gives sign cancellation.
src = r'''
#include <cstdint>
extern "C" void column(const uint8_t*gs,const int*ends,int m,
                       const uint8_t*dom,const uint8_t*row,const uint8_t*heights,
                       int ncol,int*out){
    for(int t=0;t<m;t++){
        int z=0;
        for(int j=(t?ends[t-1]:0);j<ends[t];j++){
            const uint8_t*g=gs+16*j;
            int pos=0,par=0;bool ok=true;
            for(int c=0;c<ncol && ok;c++){
                unsigned seen=0;int h=heights[c];
                for(int l=0;l<h;l++){
                    int a=row[g[dom[pos++]]];
                    unsigned bit=1u<<a;
                    if(a>=h || (seen&bit)){ok=false;break;}
                    par^=__builtin_parity(seen>>a);
                    seen|=bit;
                }
            }
            if(ok)z+=par?-1:1;
        }
        out[t]=z;
    }
}
'''

class Basis:
    def __init__(self,p):
        self.p=p
        self.rows={}
        self.ids=[]
    def reduce(self,v):
        v=np.asarray(v,dtype=np.int64)%self.p
        for i in sorted(self.rows):
            if v[i]:
                v=(v-v[i]*self.rows[i])%self.p
        return v
    def add(self,v,j):
        v=self.reduce(v)
        hits=np.flatnonzero(v)
        if len(hits):
            i=int(hits[0])
            self.rows[i]=v*pow(int(v[i]),-1,self.p)%self.p
            self.ids.append(j)
    def contains(self,v):
        return not np.any(self.reduce(v))

def experiment(cycles,column):
    k=sum(map(len,cycles))
    c=bytearray(I)
    for cyc in cycles:
        for i,a in enumerate(cyc):
            c[a]=cyc[(i+1)%len(cyc)]
    c=bytes(c)
    rots=[]
    for h in product(*(range(len(s)) for s in cycles)):
        r=list(range(k))
        for s,b in zip(cycles,h):
            for i,a in enumerate(s):
                r[a]=s[(i+b)%len(s)]
        rots.append((r,sorted(range(k),key=r.__getitem__)))

    @lru_cache(None)
    def canon(raw):
        return min(bytes(16*r[raw[i]>>4]+(raw[i]&15) for i in inv)
                   for r,inv in rots)
    def key(g):
        used=(1<<k)-1
        raw=bytearray()
        for i in range(k):
            j=g[i]; d=0
            while j>=k:
                used|=1<<j
                d+=1; j=g[j]
            raw.append(16*j+d)
        un=65535^used
        ext=[]
        while un:
            a=(un&-un).bit_length()-1
            j=a; d=0
            while True:
                un^=1<<j
                d+=1; j=g[j]
                if j==a:
                    break
            ext.append(d)
        return canon(bytes(raw))+bytes(sorted(ext))

    localodd={swap(pin,i,j) for pin in (I,c) for i,j in T}
    local={swap(g,i,j) for g in localodd for i,j in T}
    groups=defaultdict(list)
    for g in sorted(local):
        groups[key(g)].append(g)
    vs=sorted(groups)
    rep=[groups[v][0] for v in vs]
    sz=np.array([len(groups[v]) for v in vs],dtype=np.int64)
    ends=np.cumsum(sz).astype(np.int32)
    flat=b''.join(g for v in vs for g in groups[v])
    target=np.array([int(h in (I,c)) for h in rep],dtype=np.int64)
    assert sum(target)==2
    near=sorted({key(g) for g in localodd})
    nearpos={v:i for i,v in enumerate(near)}
    L=np.zeros((len(near),len(vs)),dtype=np.int64)
    for j,g in enumerate(rep):
        for a,b in T:
            i=nearpos.get(key(swap(g,a,b)))
            if i is not None:
                L[i,j]+=1
    import sympy as sp
    upper=len(vs)-sp.Matrix(L.tolist()).rank()

    # k(g)=sum of the square-tableau signs under all 24^4 row shuffles.
    # It is T-null and is 1 mod 5 by the determinant coefficient identity.
    # Thus F=(1-k)/120 is in Z_(5) pointwise and TF=1 on every odd row.
    # Here base24 = 24 * sum_{g in O} F(g), an ordinary integer.
    base24=[]
    for v in vs:
        vals=[1-k_of(g) for g in groups[v]]
        assert all(t%5==0 for t in vals)
        base24.append(sum(vals)//5)
    b5=24*target-np.array(base24,dtype=np.int64)
    b7=120*target-sz
    assert np.all(L@b5==0) and np.all(L@b7==0)
    print("branch",k,"constrained orbit coordinates",len(vs),
          "rank upper bound",upper,flush=True)

    bases={p:Basis(p) for p in (5,7,11)}
    rhs={5:b5,7:b7,11:b7}
    rng=np.random.default_rng(20261203+k)
    out=np.empty(len(vs),dtype=np.int32)
    for z in range(2500):
        shape=shapes[z%len(shapes)]
        heights=bytes(sum(a>j for a in shape) for j in range(shape[0]))
        dom=bytes(rng.permutation(16).astype(np.uint8))
        # Sample translates deliberately nonzero at a constrained permutation.
        h=rep[int(rng.integers(len(rep)))] if z%4 else (I,c)[(z//4)%2]
        row=bytearray(16)
        n=0
        for ht in heights:
            for a in range(ht):
                row[h[dom[n]]]=a
                n+=1
        column(flat,ends.ctypes.data,len(vs),dom,bytes(row),heights,len(heights),
               out.ctypes.data)
        assert not np.any(L@out)
        for p,B in bases.items():
            if len(B.rows)<upper:
                B.add(out,z)
        if all(len(B.rows)==upper for B in bases.values()):
            break
    for p,B in bases.items():
        ok=B.contains(rhs[p])
        print(" p",p,"translated integral kernel rank",len(B.rows),
              "target in span",ok,"full pinned quotient feasible modulo p",ok,
              "all powers certified by unit minor",ok and len(B.rows)==upper,
              flush=True)
        if ok and len(B.rows)==upper:
            print("  reproducible independent sample indices:",B.ids,flush=True)

with tempfile.TemporaryDirectory(dir=".") as name:
    d=Path(name).resolve()
    (d/"k.cpp").write_text(src)
    subprocess.run([shutil.which("g++") or "clang++","-O3","-shared","-fPIC",
                    str(d/"k.cpp"),"-o",str(d/"k.so")],check=True)
    lib=ctypes.CDLL(str(d/"k.so"))
    lib.column.argtypes=[ctypes.c_char_p,ctypes.c_void_p,ctypes.c_int,
                         ctypes.c_char_p,ctypes.c_char_p,ctypes.c_char_p,
                         ctypes.c_int,ctypes.c_void_p]
    lib.column.restype=None
    for cycles in [((0,1,2,3,4),),((0,1,2,3),(4,5))]:
        experiment(cycles,lib.column)
```
