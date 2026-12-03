```python
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, product
from math import gcd
import ctypes, shutil, subprocess, tempfile
from pathlib import Path
import numpy as np
import sympy as sp

# Interpolate all pinned/forbidden coordinates using genuine global kernel
# functions. A translate of a zero-transposition-character irreducible
# character has zero convolution with T at EVERY permutation.
I = bytes(range(16))
T = tuple(combinations(range(16), 2))

@lru_cache(None)
def parts(n, cap=16):
    if not n:
        return ((),)
    return tuple((j,)+q for j in range(1,min(cap,n)+1) for q in parts(n-j,j))

@lru_cache(None)
def chi(b,p):
    if not p:
        return 1
    d = p[0]
    return sum((-1)**sum(t<z<a for z in b) *
               chi(tuple(sorted(b[:i]+(t,)+b[i+1:],reverse=True)),p[1:])
               for i,a in enumerate(b) if (t:=a-d)>=0 and t not in b)

primes = [0,2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53]
P = parts(16)
even = [p for p in P if len(p)%2==0]
codes = [int(np.prod([primes[j] for j in p],dtype=np.int64)) for p in even]
assert len(codes)==len(set(codes))
chars = {}
for p in P:
    b = tuple((p[i] if i<len(p) else 0)+15-i for i in range(16))
    if chi(b,(2,)+(1,)*14)==0:
        chars.setdefault(tuple(chi(b,q) for q in even),p)
assert len(chars)==7
lookup = np.zeros((65537,7),dtype=np.int64)
lookup[codes,:] = np.array(list(chars),dtype=np.int64).T

src = r'''
#include <cstdint>
extern "C" void types(const uint8_t*g,const uint8_t*h,int n,int32_t*out){
    const int prime[]={0,2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53};
    int inv[16];for(int i=0;i<16;i++)inv[h[i]]=i;
    for(int j=0;j<n;j++,g+=16){
        unsigned left=65535;int code=1;
        while(left){
            int i=__builtin_ctz(left),a=i,l=0;
            do{left^=1u<<a;a=inv[g[a]];l++;}while(a!=i);
            code*=prime[l];
        }
        out[j]=code;
    }
}
'''
def swap(g,i,j):
    a=bytearray(g)
    a[i],a[j]=a[j],a[i]
    return bytes(a)

def echelon(A,b,p):
    B=np.column_stack((A%p,b%p)).astype(np.int64)
    h=0
    piv=[]
    for j in range(A.shape[1]):
        hits=np.flatnonzero(B[h:,j])
        if not len(hits):
            continue
        i=h+int(hits[0])
        B[[h,i]]=B[[i,h]]
        B[h,:]=B[h,:]*pow(int(B[h,j]),-1,p)%p
        ids=h+1+np.flatnonzero(B[h+1:,j])
        B[ids,:]=(B[ids,:]-B[ids,j,None]*B[h,:])%p
        piv.append(j)
        h+=1
        if h==len(b):
            break
    if np.any(B[h:,-1]):
        return h,False
    x=np.zeros(A.shape[1],dtype=np.int64)
    for i in reversed(range(h)):
        x[piv[i]]=(B[i,-1]-B[i,:-1]@x)%p
    assert np.array_equal(((A%p)@x)%p,b%p)
    return h,True

def experiment(cycles,types):
    k=sum(map(len,cycles))
    c=bytearray(I)
    for cyc in cycles:
        for i,a in enumerate(cyc):
            c[a]=cyc[(i+1)%len(cyc)]
    c=bytes(c)
    rotations=[]
    for h in product(*(range(len(cyc)) for cyc in cycles)):
        r=list(range(k))
        for cyc,s in zip(cycles,h):
            for i,a in enumerate(cyc):
                r[a]=cyc[(i+s)%len(cyc)]
        rotations.append((r,sorted(range(k),key=r.__getitem__)))

    @lru_cache(None)
    def canon(raw):
        return min(bytes(16*r[raw[i]>>4]+(raw[i]&15) for i in inv)
                   for r,inv in rotations)
    def key(g):
        used=(1<<k)-1
        raw=bytearray(k)
        for i in range(k):
            j=g[i];d=0
            while j>=k:
                used|=1<<j
                d+=1
                j=g[j]
            raw[i]=16*j+d
        un=65535^used
        ext=[]
        while un:
            a=(un&-un).bit_length()-1
            j=a;d=0
            while True:
                un^=1<<j
                j=g[j];d+=1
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
    flat=b''.join(g for v in vs for g in groups[v])
    offsets=np.r_[0,np.cumsum(sz)[:-1]]
    out=np.empty(len(local),dtype=np.int32)
    m=len(vs)
    # S[i,j,l] = sum over g in constrained orbit i of chi_l(g h_j^-1).
    S=np.empty((m,m,7),dtype=np.int64)
    for j,h in enumerate(rep):
        types(flat,h,len(local),out.ctypes.data)
        S[:,j,:]=np.add.reduceat(lookup[out,:],offsets,axis=0)
    assert np.array_equal(S*sz[None,:,None],S.transpose(1,0,2)*sz[:,None,None])

    near=sorted({key(g) for g in localodd})
    npos={v:i for i,v in enumerate(near)}
    L=np.zeros((len(near),m),dtype=np.int64)
    for j,g in enumerate(rep):
        for i,l in T:
            r=npos.get(key(swap(g,i,l)))
            if r is not None:
                L[r,j]+=1
    rL=sp.Matrix(L.tolist()).rank()
    target=np.array([int(h in (I,c)) for h in rep],dtype=np.int64)
    b=120*target-sz
    M=S.reshape(m,-1)
    assert np.all(L@M==0) and np.all(L@b==0)
    print("branch",k,"fixed orbit coordinates",m,"exact local dependencies",rL,
          "rational interpolation rank upper bound",m-rL,flush=True)

    for name,A,rhs in [
        ("orbit counts; individual translates",M,b),
        ("point densities; H-summed translates",S.transpose(1,0,2).reshape(m,-1),
         120*target-1)]:
        # Divide integral equalities by their common integer content before
        # reducing mod p. A solution still satisfies the original equalities.
        ds=np.gcd.reduce(np.abs(np.column_stack((A,rhs))),axis=1)
        ds[ds==0]=1
        A=A//ds[:,None]
        rhs=rhs//ds
        print(name,flush=True)
        for p in (7,11,13,17,101,1009):
            r,ok=echelon(A,rhs,p)
            # If r=m-rL, pivot columns form a basis over Q with a minor
            # invertible mod p. Since rhs obeys the rational dependencies,
            # solving this minor gives coefficients in Z localized at p.
            print(" p",p,"rank",r,"exact mod-p interpolant",ok,
                  "all p-powers certified",ok and r==m-rL,flush=True)

with tempfile.TemporaryDirectory(dir=".") as name:
    d=Path(name).resolve()
    (d/"t.cpp").write_text(src)
    subprocess.run([shutil.which("g++") or "clang++","-O3","-shared","-fPIC",
                    str(d/"t.cpp"),"-o",str(d/"t.so")],check=True)
    lib=ctypes.CDLL(str(d/"t.so"))
    lib.types.argtypes=[ctypes.c_char_p,ctypes.c_char_p,ctypes.c_int,ctypes.c_void_p]
    lib.types.restype=None
    for cyc in [((0,1,2,3,4),),((0,1,2,3),(4,5))]:
        experiment(cyc,lib.types)
```
