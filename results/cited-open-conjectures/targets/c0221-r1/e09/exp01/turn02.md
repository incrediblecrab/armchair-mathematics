```python
import ctypes, os, shutil, subprocess, tempfile, time
from functools import lru_cache
import numpy as np

P = 65537
samples = [None, (2,3,5,7,11), (63290,42538,62454,10755,23000),
           (9836,4327,5733,17037,37549), (25225,42147,58675,31377,63708)]
src = r'''
#include <algorithm>
#include <cstdint>
#include <vector>
constexpr int p=65537;
static inline int center(int z) { return z>32768 ? z-p : (z< -32768 ? z+p : z); }
extern "C" int elim(int32_t *a, int nr, int nc, int32_t *idx) {
    std::vector<int> inv(p), end(nc);
    std::fill(idx,idx+nc,-1);
    inv[1]=1;
    for(int i=2;i<p;i++) inv[i]=p-(int64_t)(p/i)*inv[p%i]%p;
    int rank=0;
    for(int r=0;r<nr && rank<nc;r++){
        int32_t *v=a+(int64_t)r*nc;
        int e=nc;
        while(e && !v[e-1]) --e;
        for(int i=0;i<e;i++){
            int f=center(v[i]);
            if(!f){v[i]=0;continue;}
            if(idx[i]<0){
                int g=inv[f<0?f+p:f];
                for(int j=i;j<e;j++) v[j]=center((int64_t)v[j]*g%p);
                idx[i]=r; end[i]=e; ++rank; break;
            }
            const int32_t *w=a+(int64_t)idx[i]*nc;
            int b=end[i];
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
@lru_cache(None)
def comp(d,n):
    if n==1: return ((d,),)
    return tuple((i,)+u for i in range(d+1) for u in comp(d-i,n-1))

def inc(u,j,k):
    return u[:j]+(u[j]+k,)+u[j+1:]

def echelon(A, want_basis=False):
    nr,nc = A.shape
    I = np.full(nc,-1,dtype=np.int32)
    r = elim(A,nr,nc,I) if nr and nc else 0
    if not want_basis: return r
    J = np.flatnonzero(I>=0)
    assert len(J)==r
    return J,A[I[J]].astype(np.int64)

@lru_cache(None)
def layout(t):
    Z = comp(t,5)
    iz = {u:i for i,u in enumerate(Z)}
    inputs = [(k,u) for k in range(1,t+1) for u in comp(t-k,5)]
    dest = np.array([[iz[inc(u,j,k)] for j in range(5)] for k,u in inputs])
    return len(Z),np.array([u for k,u in inputs]),dest

def screen(t,a):
    nz,us,dest = layout(t)
    coef = np.ones_like(us) if a is None else (us+np.array(a))%P
    pure = np.zeros((len(us),nz), dtype=np.int32)
    pure[np.arange(len(us))[:,None],dest] = coef
    J,E = echelon(pure,True)
    F = np.setdiff1d(np.arange(nz),J)
    d = len(F)
    if not d: return (nz*225,len(us)*441,nz*225,0,(0,)*6)
    N = np.zeros((nz,d), dtype=np.int64)
    N[F] = np.eye(d,dtype=np.int64)
    for i in reversed(range(len(J))):
        j = J[i]
        N[j] = -(E[i,j+1:] @ N[j+1:]) % P
    assert not np.any((N[dest]*coef[:,:,None]).sum(axis=1)%P)
    T = (coef[:,:4,None]*N[dest[:,:4]])%P
    _,M = echelon(np.ascontiguousarray(T.reshape(len(us),4*d),dtype=np.int32),True)
    M = M.reshape(-1,4,d)
    null = []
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
            null.append(width-echelon(A))
    total = sum(v*m for v,m in zip(null,(1,2,1,2,2,1)))
    return (225*nz,441*len(us),225*nz-total,total,tuple(null))

with tempfile.TemporaryDirectory() as td:
    path = os.path.join(td,"elim.so")
    cc = shutil.which("c++") or shutil.which("clang++") or shutil.which("g++")
    subprocess.run([cc,"-std=c++17","-O3","-shared","-fPIC","-x","c++","-","-o",path],
                   input=src,text=True,check=True)
    lib = ctypes.CDLL(path)
    elim = lib.elim
    ptr = np.ctypeslib.ndpointer(np.int32,flags="C_CONTIGUOUS")
    elim.argtypes = [ptr,ctypes.c_int,ctypes.c_int,ptr]
    elim.restype = ctypes.c_int
    assert screen(4,samples[2]) == (15750,24696,15069,681,(20,51,99,70,108,104))
    for t in range(5,12):
        start = time.monotonic()
        results = [screen(t,a) for a in (samples if t<=10 else [None])]
        print("t",t,"classical",results[0],"unequal-weight ranks",
              [x[2] for x in results[1:]],"all centered blocks match",
              all(x==results[0] for x in results),"sec",round(time.monotonic()-start,2),
              flush=True)
```
