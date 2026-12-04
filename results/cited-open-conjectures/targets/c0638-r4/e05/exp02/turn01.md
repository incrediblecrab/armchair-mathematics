```python
import ctypes, itertools, math, os, pickle, shutil, subprocess, tempfile, time
from bisect import bisect_left
from collections import Counter
from pathlib import Path
import numpy as np
from sympy import prevprime

work = Path(tempfile.mkdtemp(prefix="lis_edge_", dir=".")).resolve()
print("Workspace:", work, flush=True)
src = r"""
#include <cstdint>
#include <vector>
#include <algorithm>
using u32=uint32_t;
using u64=uint64_t;
extern "C" void counts(u32 p, int N, int K, int nq, const int *ns,
                       const int *js, u32 *out) {
    int M=N+K-1;
    std::vector<u32> a(M+1),f(M+1),b(M+1),g(M+1),h(M+1),revf(M+1),
                     revg(M+1),reva(M+1),inv(M+1),fac2(M+1);
    a[0]=f[0]=fac2[0]=inv[1]=1;
    for(int i=1;i<=M;i++){
        if(i>1) inv[i]=p-u64(p/i)*inv[p%i]%p;
        f[i]=u64(f[i-1])*inv[i]%p*inv[i]%p;
        fac2[i]=u64(fac2[i-1])*i%p*i%p;
    }
    int q=0;
    for(int j=1;j<=K;j++){
        while(q<nq && js[q]==j){
            int n=ns[q]; out[q]=u64(f[n])*fac2[n]%p; ++q;
        }
        if(j==K) break;
        int d=M-j+1;
        for(int i=0;i<=d;i++){
            g[i]=u64(i)*f[i]%p; h[i]=u64(i)*g[i]%p;
            revf[M-i]=f[i]; revg[M-i]=g[i]; reva[M-i]=a[i];
        }
        for(int m=0;m<d;m++){
            // [z^(m+1)](f theta^2 f - (theta f)^2) = [z^m](a b).
            u64 pos=h[m+1],neg=0;
            const u32 *rf=revf.data()+M-m,*rg=revg.data()+M-m,*ra=reva.data()+M-m;
            for(int t=0;t<m;t++){
                pos+=u64(h[t+1])*rf[t];
                neg+=u64(g[t+1])*rg[t]+u64(b[t])*ra[t];
            }
            int64_t x=(int64_t(pos)-int64_t(neg))%int64_t(p);
            b[m]=u32(x<0 ? x+p : x);
        }
        a.swap(f); f.swap(b);
    }
}
"""
cc = shutil.which("c++") or shutil.which("g++") or shutil.which("clang++")
assert cc, "No native compiler; use numpy convolution on the next turn."
subprocess.run([cc, "-O3", "-march=native", "-std=c++11", "-shared", "-fPIC",
                "-x", "c++", "-", "-o", str(work/"counts.so")],
               input=src, text=True, check=True)
driver = '''
import ctypes, math, time, pickle
from pathlib import Path
import numpy as np
from sympy import prevprime
work=Path(__file__).resolve().parent
fn=ctypes.CDLL(str(work/"counts.so")).counts
ip=np.ctypeslib.ndpointer(dtype=np.int32, ndim=1, flags="C_CONTIGUOUS")
up=np.ctypeslib.ndpointer(dtype=np.uint32, ndim=1, flags="C_CONTIGUOUS")
fn.argtypes=[ctypes.c_uint32,ctypes.c_int,ctypes.c_int,ctypes.c_int,ip,ip,up]
fn.restype=None

def arrays(coords):
    ns=np.array([n for n,j in coords],dtype=np.int32)
    js=np.array([j for n,j in coords],dtype=np.int32)
    return ns,js

def compute(targets,label,budget):
    coords=sorted({(r,j) for n,k in targets for r in (n,n+1)
                   for j in range(k-2,k+2)},key=lambda x:(x[1],x[0]))
    N=max(n for n,j in coords); K=coords[-1][1]
    ns,js=arrays(coords)
    bound=math.factorial(N); mod=1; primes=[]; p=1<<25
    assert min(js)>=1 and 2*(N+K)*p*p < 2**63
    while mod<=bound:
        p=int(prevprime(p)); primes.append(p); mod*=p
    assert p>N+K
    checkpoint=work/(label+"_res.npy")
    meta=work/(label+"_meta.pkl")
    with meta.open("wb") as f: pickle.dump((targets,coords,primes),f)
    if checkpoint.exists():
        res=np.lib.format.open_memmap(checkpoint,mode="r+")
    else:
        res=np.lib.format.open_memmap(checkpoint,mode="w+",dtype=np.uint32,
                                       shape=(len(primes),len(coords)))
    marker=work/(label+"_done")
    first=int(marker.read_text()) if marker.exists() else 0
    start=time.monotonic()
    for i in range(first,len(primes)):
        fn(primes[i],N,K,len(coords),ns,js,res[i])
        if i==first or (i+1)%50==0:
            print(label,i+1,"/",len(primes),"primes; seconds",round(time.monotonic()-start,2),flush=True)
        if time.monotonic()-start>budget and i+1<len(primes):
            res.flush(); marker.write_text(str(i+1))
            print("Checkpointed",label,i+1,flush=True)
            return
    res.flush(); marker.write_text(str(len(primes)))
    acc=[0]*len(coords); M=1
    for p,row in zip(primes,res):
        inv=pow(M,-1,p)
        acc=[a+M*(((b-a)*inv)%p) for a,b in zip(acc,row.tolist())]
        M*=p
    facts={r:math.factorial(r) for r in set(ns.tolist())}
    assert M>bound and all(0<=a<=facts[r] for (r,j),a in zip(coords,acc))
    C=dict(zip(coords,acc))
    with (work/(label+"_C.pkl")).open("wb") as f: pickle.dump((targets,C),f)
    print(label,"complete:",len(targets),"centers,",len(coords),"cumulatives,",
          len(primes),"primes,",M.bit_length(),"CRT bits",flush=True)
    return C
'''
(work/"engine.py").write_text(driver)
import sys
sys.path.insert(0,str(work))
import engine

coords=[(7,j) for j in range(1,8)]
ns,js=engine.arrays(coords); out=np.empty(7,np.uint32)
engine.fn(33554393,7,7,7,ns,js,out) if False else None
p=int(prevprime(1<<25)); engine.fn(p,7,7,7,ns,js,out)
hist=[0]*8
for w in itertools.permutations(range(7)):
    tails=[]
    for x in w:
        i=bisect_left(tails,x)
        if i==len(tails): tails.append(x)
        else: tails[i]=x
    hist[len(tails)]+=1
assert out.tolist()==list(itertools.accumulate(hist))[1:]
print("Enumeration cross-check, row 7:",hist[1:],flush=True)

def inside(n,k):
    # (k-2 sqrt(n))^6 <= 4096 n, with the radical comparison exact.
    a=k**6+60*k**4*n+240*k*k*n*n+64*n**3-4096*n
    b=12*k**5+160*k**3*n+192*k*n*n
    return a<=0 or a*a<=n*b*b

targets=[(n,k) for n in range(512,1024)
         for k in range(2*math.isqrt(n)-15,2*math.isqrt(n)+17) if inside(n,k)]
C=engine.compute(targets,"band",190)
if C is not None:
    def D(v): return v[1]**2-v[0]*v[2]
    def sgn(x): return (x>0)-(x<0)
    signs=Counter(); weakest=None
    for n,k in targets:
        old=[C[n,j]-C[n,j-1] for j in range(k-1,k+2)]
        Q=[C[n+1,j]-C[n+1,j-1] for j in range(k-1,k+2)]
        J={j:(n+1)*C[n,j]-C[n+1,j] for j in range(k-2,k+2)}
        S=[(n+1)*a-J[j] for j,a in zip(range(k-1,k+2),old)]
        I=[J[j-1] for j in range(k-1,k+2)]
        assert all(s>=0 and i>=0 and s+i==q for s,i,q in zip(S,I,Q))
        d=D(Q); ds=D(S); di=D(I); cross=d-ds-di
        signs[sgn(d),sgn(d-(n+1)**2*D(old)),sgn(cross),sgn(ds),sgn(di),
              sgn(cross**2-4*ds*di)]+=1
        score=10**24*d//Q[1]**2
        if weakest is None or score<weakest[0]: weakest=(score,n+1,k)
        if d<0: print("VIOLATION, row,k,exact triple in hex:",n+1,k,[hex(x) for x in Q])
    print("Signs (Dnew,change,cross,Ds,Di,quadratic discriminant):",sorted(signs.items()))
    print("Smallest floor(10^24 Dnew/Qk^2), row, k:",weakest)
```
