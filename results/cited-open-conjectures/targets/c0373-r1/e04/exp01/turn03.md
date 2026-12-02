```python
import ctypes
import math
import pathlib
import shutil
import subprocess
import tempfile
import time
from collections import Counter
from itertools import groupby

import numpy as np
from sympy import prevprime

N = 700
t0 = time.monotonic()

# Write D_k(z) for Gessel's determinant, z=ts. Its matrix entries are
# mixed derivatives d_t^i d_s^j D_1(ts), for 0-based i,j: differentiating
# the symbol exp(t*y+s/y) shifts the Laurent coefficient. Differentiating
# the determinant leaves only its last row or column. Desnanot-Jacobi gives
# D_{k-1} D_{k+1} = D_k (z D_k')' - z (D_k')^2.
# Each forward step costs one coefficient of precision; start through 2N.
src = r'''
#include <algorithm>
#include <cstdint>
#include <vector>
using U=uint32_t;
using W=uint64_t;
using V=std::vector<U>;

static inline W dot(const U *a,const U *b,int n) {
    W s=0;
    for(int i=0;i<n;++i) s+=W(a[i])*b[-i];
    return s;
}

extern "C" void triangle(int N,U p,U *out) {
    const int H=2*N;
    V inv(H+1,1),fac(H+1,1),ifac(H+1,1);
    V prev(H+1),cur(H+1),next(H+1),der(H+1),theta(H+1);
    for(int i=2;i<=H;++i) {
        inv[i]=p-W(p/i)*inv[p%i]%p;
        ifac[i]=W(ifac[i-1])*inv[i]%p;
        fac[i]=W(fac[i-1])*i%p;
    }
    prev[0]=1;
    for(int j=0;j<=H;++j) cur[j]=W(ifac[j])*ifac[j]%p;
    for(int k=1;k<=N;++k) {
        for(int n=k;n<=N;++n)
            out[n*(N+1)+k]=W(cur[n]+p-prev[n])*fac[n]%p*fac[n]%p;
        if(k==N) break;
        int h=H-k-1;
        for(int j=0;j<=h;++j) {
            der[j]=W(j+1)*cur[j+1]%p;
            theta[j]=W(j+1)*der[j]%p;
        }
        // Every permutation of size j<=k+1 has LIS at most k+1.
        std::copy_n(ifac.data(),k+2,next.data());
        for(int j=k+2;j<=h;++j) {
            W add=dot(cur.data(),theta.data()+j,j+1)%p;
            // Both sums together are < 2*(2N)*2^52 < 2^64.
            W sub=dot(der.data(),der.data()+j-1,j)
                 +dot(prev.data()+1,next.data()+j-1,j);
            next[j]=(add+p-sub%p)%p;
        }
        prev.swap(cur); cur.swap(next);
    }
}
'''

def offset(n):
    return (n-401)*(n+400)//2

def scan(a, bits):
    # q_i = a_{i-1}a_{i+1}/a_i^2. Endpoints have q=0.
    # All bounds below are integers in units of 1/S.
    S = 1 << bits
    lo, hi = [0], [0]
    for u,v,w in zip(a,a[1:],a[2:]):
        d,rem = divmod((u*w)<<bits, v*v)
        lo.append(d)
        hi.append(d+bool(rem))
    lo.append(0)
    hi.append(0)
    trace = []
    for r in range(20):
        i = max(range(len(a)), key=lo.__getitem__)
        if any(hi[j]>=lo[i] for j in range(len(a)) if j!=i):
            return None
        if lo[i] > S:
            return ("negative",r+1,i+1)
        if hi[i] >= S or not lo[i]:
            return None
        f = 10**12*S//hi[i]
        if f != 10**12*S//lo[i]:
            return None
        trace.append((r,i+1,f))
        if 3*hi[i] <= S:
            return ("cert",trace)
        if 3*lo[i] <= S:
            return None
        # q'_j = (q_j/(1-q_j))^2 (1-q_{j-1})(1-q_{j+1}).
        nl,nh = [0],[0]
        for j in range(1,len(a)-1):
            l,h = lo[j],hi[j]
            nl.append(l*l*(S-hi[j-1])*(S-hi[j+1])//(S*(S-l)**2))
            num = h*h*(S-lo[j-1])*(S-lo[j+1])
            nh.append(-((-num)//(S*(S-h)**2)))
        lo,hi = nl+[0],nh+[0]
    raise ArithmeticError("no stopping condition through r=19")

facts = [math.factorial(n) for n in range(N+1)]
ps = []
M,p = 1,2**26
while M <= facts[N]:
    p = int(prevprime(p))
    ps.append(p)
    M *= p
assert len(ps)%2==0 and ps[-1]>2*N
first = [(p,q,pow(p,-1,q)) for p,q in zip(ps[::2],ps[1::2])]
products = [p*q for p,q,_ in first]
levels = []
while len(products)>1:
    pairs = [(p,q,pow(p,-1,q)) for p,q in zip(products[::2],products[1::2])]
    levels.append(pairs)
    products = [p*q for p,q,_ in pairs]+(products[-1:] if len(products)%2 else [])
assert products==[M]

with tempfile.TemporaryDirectory(prefix="lis_exact_") as tmp:
    root = pathlib.Path(tmp)
    (root/"t.cpp").write_text(src)
    cc = shutil.which("g++") or shutil.which("clang++") or shutil.which("c++")
    assert cc
    subprocess.run([cc,"-std=c++11","-O3","-march=native","-shared","-fPIC",
                    str(root/"t.cpp"),"-o",str(root/"t.so")],check=True)
    lib = ctypes.CDLL(str(root/"t.so"))
    lib.triangle.argtypes = [ctypes.c_int,ctypes.c_uint32,
                             np.ctypeslib.ndpointer(np.uint32,flags="C_CONTIGUOUS")]
    lib.triangle.restype = None
    mods = np.memmap(root/"residues",mode="w+",dtype=np.uint32,
                     shape=(len(ps),offset(701)))
    tri = np.zeros((N+1,N+1),dtype=np.uint32)
    for i,p in enumerate(ps):
        lib.triangle(N,p,tri)
        assert list(tri[10,1:11])==[1,16795,569794,1604098,1100902,296326,38281,2521,81,1]
        assert np.all(tri.sum(axis=1,dtype=np.uint64)[1:]%p==[f%p for f in facts[1:]])
        mods[i] = np.concatenate([tri[n,1:n+1] for n in range(401,701)])
        if i==0 or (i+1)%54==0:
            print("Gessel triangles",i+1,"/",len(ps),"seconds",round(time.monotonic()-t0,2),flush=True)

    def reconstruct(start,stop):
        sl = slice(offset(start),offset(stop))
        xs = []
        for j,(p,q,inv) in enumerate(first):
            a = mods[2*j,sl].astype(np.uint64)
            b = mods[2*j+1,sl].astype(np.uint64)
            xs.append((a+p*(((b+2*q-a)*inv)%q)).astype(object))
        for pairs in levels:
            ys = [a+p*(((b-a)*inv)%q)
                  for a,b,(p,q,inv) in zip(xs[::2],xs[1::2],pairs)]
            xs = ys+(xs[-1:] if len(xs)%2 else [])
        flat = xs[0].tolist()
        pos = 0
        for n in range(start,stop):
            a = flat[pos:pos+n]
            pos += n
            assert min(a)>0 and sum(a)==facts[n]
            assert a[0]==a[-1]==1 and a[1]==math.comb(2*n,n)//(n+1)-1
            assert a[-2]==(n-1)**2
            assert a[-3]==(n*(n-3)//2)**2+math.comb(n-1,2)**2
            yield n,a
        assert pos==len(flat)

    traces = {}
    for firstn,end in [(670,691),(401,670),(691,701)]:
        for start in range(firstn,end,8):
            for n,a in reconstruct(start,min(start+8,end)):
                for bits in (192,384,768,1536):
                    res = scan(a,bits)
                    if res is not None:
                        break
                assert res is not None,("unresolved",n)
                if res[0]=="negative":
                    _,r,k = res
                    window = [a[j-1] if 1<=j<=n else 0 for j in range(k-r,k+r+1)]
                    print("CANDIDATE n,k,r =",n,k,r,"initial window in hex =",list(map(hex,window)),flush=True)
                    raise SystemExit
                traces[n] = res[1]
                if 670<=n<=690:
                    print("n",n,"(r,k,floor(10^12*min ratio))",res[1][-2:],flush=True)
        print("completed band",firstn,end-1,"elapsed",round(time.monotonic()-t0,2),flush=True)
    del mods

assert set(traces)==set(range(401,701))
print("total rows",len(traces),"total coefficients",sum(traces),"CRT modulus bits",M.bit_length())
for r,g in groupby(sorted(traces),key=lambda n:traces[n][-1][0]):
    ns=list(g)
    print("first certificate order",r,"range",ns[0],ns[-1],"count",len(ns))
def predicted_floor(n):
    return 2*n-math.isqrt(2*n*n)-1
def kprev(n):
    return traces[n][-2][1]
print("preceding minimizer minus floor((2-sqrt(2))*n):",
      sorted(Counter(kprev(n)-predicted_floor(n) for n in traces).items()))
for n in (401,500,600,700):
    print("n",n,"last two orders",traces[n][-2:])
for start in range(401,701,50):
    print("preceding minimizing k, n starting at",start,":",
          ",".join(str(kprev(n)) for n in range(start,start+50)))
```
