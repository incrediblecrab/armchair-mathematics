```python
import ctypes, itertools as it, math, os, shutil, subprocess, tempfile
from functools import lru_cache
import numpy as np

P = 65537

@lru_cache(None)
def comp(d,n):
    if n==1: return ((d,),)
    return tuple((i,)+u for i in range(d+1) for u in comp(d-i,n-1))

def partitions(n):
    if n==0:
        yield ()
        return
    for B in partitions(n-1):
        for i in range(len(B)):
            yield B[:i]+(B[i]+(n-1,),)+B[i+1:]
        yield B+((n-1,),)

parts=list(partitions(5))
artin=list(it.product(*(range(j+1) for j in range(5))))
perms={v:(-1)**sum(x>y for i,x in enumerate(v) for y in v[i+1:])
       for s in range(1,6) for v in it.permutations(range(s))}

@lru_cache(None)
def cluster_harm(B,t):
    # Classical coefficients of shifted products of block Vandermonde alternants,
    # restricted to global Artin coordinates for a lower bound on independence.
    U=[u for u in artin if sum(u)==t]
    bounds=[0]*5
    for block in B:
        for i,j in enumerate(block): bounds[j]=i
    rows=[]
    for v in it.product(*(range(i+1) for i in bounds)):
        if sum(v)+t!=sum(bounds): continue
        row=[math.prod(perms.get(tuple(u[j]+v[j] for j in block),0)
                       for block in B) for u in U]
        if any(row): rows.append(row)
    return rows

@lru_cache(None)
def light_groups(B,b):
    # Every monomial in a surviving class has the same value after
    # identifying light coordinates within blocks, with column 5 centered at zero.
    groups={}
    for i,y in enumerate(comp(b,4)):
        v=y+(0,)
        if any(v[j] for block in B if 4 in block for j in block): continue
        key=tuple(sum(v[j] for j in block) for block in B if 4 not in block)
        groups.setdefault(key,[]).append(i)
    return list(groups.values())

src=r'''
#include <cstdint>
#include <vector>
extern "C" int rankp(int32_t *a,int nr,int nc){
    const int p=65537;
    std::vector<int> inv(p),end(nc);
    std::vector<int32_t*> piv(nc,nullptr);
    inv[1]=1; for(int i=2;i<p;i++) inv[i]=p-(int64_t)(p/i)*inv[p%i]%p;
    int rank=0;
    for(int r=0;r<nr && rank<nc;r++){
        int32_t *v=a+(int64_t)r*nc; int e=nc;
        while(e && !v[e-1]) --e;
        for(int i=0;i<e;i++){
            int f=v[i]; if(f>32768) f-=p; if(f< -32768) f+=p;
            if(!f){v[i]=0;continue;}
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
def cert(t,b,c):
    dim=sum(sum(u)==t for u in artin)
    nb,nc=len(comp(b,4)),len(comp(c,4))
    blocks=[]
    for part in parts:
        H=cluster_harm(part,t)
        if not H: continue
        H=np.array(H,dtype=np.int32)
        for Y,W in it.product(light_groups(part,b),light_groups(part,c)):
            A=np.zeros((len(H),nb,nc,dim),dtype=np.int32)
            for i,j in it.product(Y,W): A[:,i,j,:]=H
            blocks.append(A.reshape(len(H),-1))
    if not blocks: return 0
    A=np.vstack(blocks)
    return rankp(A,*A.shape)

old={2:(9,31,100,65,191,340),3:(15,46,120,81,180,244),
     4:(20,51,99,70,108,104),5:(22,44,59,44,44,31),
     6:(20,29,24,19,11,6),7:(15,14,6,5,1,0),
     8:(9,5,1,1,0,0),9:(4,1,0,0,0,0),10:(1,0,0,0,0,0)}
with tempfile.TemporaryDirectory() as td:
    path=os.path.join(td,"rank.so")
    cc=shutil.which("c++") or shutil.which("g++") or shutil.which("clang++")
    subprocess.run([cc,"-O3","-std=c++17","-shared","-fPIC","-x","c++","-","-o",path],
                   input=src,text=True,check=True)
    lib=ctypes.CDLL(path)
    rankp=lib.rankp
    rankp.argtypes=[np.ctypeslib.ndpointer(np.int32,flags="C_CONTIGUOUS"),
                    ctypes.c_int,ctypes.c_int]
    rankp.restype=ctypes.c_int
    for t,upper in old.items():
        lower=tuple(cert(t,b,c) for b in range(3) for c in range(b+1))
        print(t,"partition-lift ranks",lower,"deficits",
              tuple(x-y for x,y in zip(upper,lower)),flush=True)
```
