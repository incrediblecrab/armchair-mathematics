```python
import ctypes, itertools, math, os, random, shutil, subprocess, tempfile, time
from functools import lru_cache
import numpy as np

P = 65537
tmp = tempfile.TemporaryDirectory()
cc = shutil.which("c++") or shutil.which("g++") or shutil.which("clang++")
if cc:
    src = r'''
#include <cstdint>
#include <vector>
extern "C" int rankp(int32_t *a, int nr, int nc) {
    constexpr int p=65537;
    std::vector<int> inv(p), end(nc);
    std::vector<int32_t*> piv(nc,nullptr);
    inv[1]=1;
    for(int i=2;i<p;i++) inv[i]=p-(int64_t)(p/i)*inv[p%i]%p;
    int rank=0;
    for(int r=0;r<nr && rank<nc;r++){
        int32_t *v=a+(int64_t)r*nc;
        int e=nc;
        while(e && !v[e-1]) --e;
        for(int i=0;i<e;i++){
            int f=v[i];
            if(f>32768) f-=p;
            if(f< -32768) f+=p;
            if(!f) continue;
            if(!piv[i]){
                int g=inv[f<0?f+p:f];
                for(int j=i;j<e;j++){
                    int z=(int64_t)v[j]*g%p;
                    v[j]=z>32768?z-p:(z< -32768?z+p:z);
                }
                piv[i]=v; end[i]=e; ++rank; break;
            }
            auto w=piv[i]; int b=end[i];
            for(int j=i+1;j<b;j++){
                int s=v[j]-f*w[j]+32768;
                v[j]=(s&65535)-32768-(s>>16);
            }
            v[i]=0; if(b>e) e=b;
        }
    }
    return rank;
}
'''
    libpath = os.path.join(tmp.name, "rank.so")
    subprocess.run([cc, "-std=c++17", "-O3", "-shared", "-fPIC", "-x", "c++",
                    "-", "-o", libpath], input=src, text=True, check=True)
    lib = ctypes.CDLL(libpath)
    rankp = lib.rankp
    rankp.argtypes = [np.ctypeslib.ndpointer(np.int32, flags="C_CONTIGUOUS"),
                      ctypes.c_int, ctypes.c_int]
    rankp.restype = ctypes.c_int

@lru_cache(None)
def comp(d,n):
    if n == 1: return ((d,),)
    return tuple((i,)+u for i in range(d+1) for u in comp(d-i,n-1))

def inc(u,j,k):
    return u[:j]+(u[j]+k,)+u[j+1:]

def rref(A):
    A = np.array(A, dtype=np.int64, copy=True) % P
    piv = []
    for j in range(A.shape[1]):
        i = len(piv)
        nz = np.flatnonzero(A[i:,j])
        if not len(nz): continue
        v = i+int(nz[0])
        A[[i,v]] = A[[v,i]]
        A[i] = A[i]*pow(int(A[i,j]),-1,P) % P
        c = A[:,j].copy()
        c[i] = 0
        A = (A-c[:,None]*A[i]) % P
        piv.append(j)
        if len(piv)==len(A): break
    return A[:len(piv)], piv

def rank(A):
    if not A.size: return 0
    if cc: return rankp(A,*A.shape)
    return len(rref(A)[1])

def screen(t,a):
    Z = comp(t,5)
    iz = {u:i for i,u in enumerate(Z)}
    inputs = [(k,u) for k in range(1,t+1) for u in comp(t-k,5)]
    dest = np.array([[iz[inc(u,j,k)] for j in range(5)] for k,u in inputs])
    coef = np.array([[1 if a is None else (a[j]+u[j])%P for j in range(5)]
                     for k,u in inputs], dtype=np.int64)
    pure = np.zeros((len(inputs),len(Z)), dtype=np.int64)
    pure[np.arange(len(inputs))[:,None],dest] = coef
    R,J = rref(pure)
    F = [j for j in range(len(Z)) if j not in J]
    d = len(F)
    N = np.zeros((len(Z),d), dtype=np.int64)
    N[F] = np.eye(d,dtype=np.int64)
    N[J] = -R[:,F] % P

    # Quotient by every pure slot. Translate the light variables by column 5:
    # in the new mixed generators column 5 is zero, and its two light
    # variables are free. The same coefficient tensor serves all (h,s) != 0.
    T = (coef[:,:4,None]*N[dest[:,:4]]) % P
    M = rref(T.reshape(len(inputs),4*d))[0].reshape(-1,4,d)
    null = {}
    for b in range(3):
        for c in range(b+1):
            B,C = comp(b,4),comp(c,4)
            ib,ic = {v:i for i,v in enumerate(B)},{v:i for i,v in enumerate(C)}
            slots = [(h,s,y,w) for h in range(b+1) for s in range(c+1) if h+s
                     for y in comp(b-h,4) for w in comp(c-s,4)]
            width = len(B)*len(C)*d
            A = np.zeros((len(slots)*len(M),width), dtype=np.int32)
            for i,(h,s,y,w) in enumerate(slots):
                for j in range(4):
                    pos = (ib[inc(y,j,h)]*len(C)+ic[inc(w,j,s)])*d
                    A[i*len(M):(i+1)*len(M),pos:pos+d] = M[:,j,:]
            null[b,c] = width-rank(A)
    total = sum(v*(1 if b==c else 2) for (b,c),v in null.items())
    target = len(Z)*225
    return (target,len(inputs)*441,target-total,total,
            tuple(null[b,c] for b in range(3) for c in range(b+1)))

rng = random.Random(10113654)
samples = [None,(2,3,5,7,11)] + [tuple(rng.sample(range(1,P-3),5)) for _ in range(3)]
print("m =",2*P+1,"; ordered a tuples:",samples,flush=True)
print("t sample : target, sources, rank, nullity, centered nullities (00,10,11,20,21,22)",flush=True)
for t in (2,3,4):
    for i,a in enumerate(samples):
        start = time.monotonic()
        result = screen(t,a)
        print(t,i,":",result,"seconds",round(time.monotonic()-start,2),flush=True)
tmp.cleanup()
```
