```python
import ctypes, itertools, math, os, shutil, subprocess, tempfile, time
from functools import lru_cache
import numpy as np

P = 65537
nulls = {2:(9,31,100,65,191,340), 3:(15,46,120,81,180,244),
         4:(20,51,99,70,108,104)}

@lru_cache(None)
def comp(d,n):
    if n==1: return ((d,),)
    return tuple((i,)+u for i in range(d+1) for u in comp(d-i,n-1))

def inc2(u,i,x,j,y):
    v=list(u)
    if x: v[i]+=x
    if y: v[j]+=y
    return tuple(v)

def perm(g,v):
    v=list(v)
    if g&1: v[0],v[1]=v[1],v[0]
    if g&2: v[2],v[3]=v[3],v[2]
    return tuple(v)

def permj(g,j):
    return j^int(bool(g & (1 if j<2 else 2)))

@lru_cache(None)
def orbit_sources(t,b,c):
    out=[]
    for u,y,w in itertools.product(comp(t,5),comp(b,4),comp(c,4)):
        o=[(perm(g,u),perm(g,y),perm(g,w)) for g in range(4)]
        if (u,y,w)==min(o):
            stab=[g for g,v in enumerate(o) if v==o[0]]
            out.append((u,y,w,stab))
    return out

@lru_cache(None)
def marked_ker(t,b,c,n=5):
    # Positive degree in each of n independent triples; the extra Z is free.
    if n==0: return int(b==c==0)
    return sum(marked_ker(t-i,b-h,c-s,n-1) for i in range(t+1)
               for h in range(b+1) for s in range(c+1) if i+h+s)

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
def marked_K(t,b,c):
    slots=list(itertools.product(range(1,t+1),range(b+1),range(c+1)))
    sources=[[] for _ in range(4)]
    for (k,h,s),(l,a,d) in itertools.combinations(slots,2):
        if k+l>t or h+a>b or s+d>c: continue
        for u,y,w,stab in orbit_sources(t-k-l,b-h-a,c-s-d):
            for chi in range(4):
                if all((chi&g).bit_count()%2==0 for g in stab):
                    sources[chi].append((k,h,s,l,a,d,u,y,w))
    ids=[{} for _ in range(4)]
    widths=[0]*4
    for j,u,y,w in itertools.product(range(4),comp(t,5),comp(b,4),comp(c,4)):
        if not u[j]: continue
        key=(j,u,y,w)
        o=[(permj(g,j),perm(g,u),perm(g,y),perm(g,w)) for g in range(4)]
        if key!=min(o): continue
        stab=[g for g,v in enumerate(o) if v==key]
        for chi in range(4):
            if any((chi&g).bit_count()%2 for g in stab): continue
            idx=widths[chi]; widths[chi]+=1
            for g,v in enumerate(o):
                ids[chi][v]=(idx,(-1)**((chi&g).bit_count()%2))
    ans=0
    for chi in range(4):
        A=np.zeros((len(sources[chi]),widths[chi]),dtype=np.int32)
        idx=ids[chi]
        for r,(k,h,s,l,a,d,u,y,w) in enumerate(sources[chi]):
            for i,j in itertools.permutations(range(5),2):
                if (i==4 and h+s) or (j==4 and a+d): continue
                tag=(inc2(u,i,k,j,l),inc2(y,i,h,j,a),inc2(w,i,s,j,d))
                for v,sgn in ((i,1),(j,-1)):
                    if v==4: continue
                    e=idx.get((v,)+tag)
                    if e: A[r,e[0]]+=sgn*e[1]
        if A.size: ans+=rankp(A,*A.shape)
    return ans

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
    print("t b c : source, classical modular rank, exact dim(ker mark), "
          "rank(marked Koszul) mod p, remaining rank gap",flush=True)
    for t in (2,3,4):
        for (b,c),null in zip(((b,c) for b in range(3) for c in range(b+1)),nulls[t]):
            S=math.comb(t+4,5)*math.comb(b+4,4)*math.comb(c+4,4)
            R=math.comb(t+4,4)*math.comb(b+3,3)*math.comb(c+3,3)-null
            H=marked_ker(t-1,b,c)
            K=marked_K(t,b,c)
            print(t,b,c,":",S,R,H,K,S-R-H-K,flush=True)
```

