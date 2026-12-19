```python
import ctypes, itertools as it, math, os, shutil, subprocess, tempfile, time
from functools import lru_cache
import numpy as np

P = 65537
nulls = {4:(20,51,99,70,108,104), 5:(22,44,59,44,44,31),
         6:(20,29,24,19,11,6), 7:(15,14,6,5,1,0),
         8:(9,5,1,1,0,0), 9:(4,1,0,0,0,0), 10:(1,0,0,0,0,0)}

@lru_cache(None)
def comp(d,n):
    if n==1: return ((d,),)
    return tuple((i,)+u for i in range(d+1) for u in comp(d-i,n-1))

zero = (0,)*5
art = {d:[u for u in comp(d,5) if all(x<=j for j,x in enumerate(u))]
       for d in range(11)}
idx = {u:i for ls in art.values() for i,u in enumerate(ls)}

def add(v,w): return tuple(x+y for x,y in zip(v,w))
def inc(v,j,n):
    if not n: return v
    return v[:j]+(v[j]+n,)+v[j+1:]

@lru_cache(None)
def perm(v,g):
    v=list(v)
    if g&1: v[0],v[1]=v[1],v[0]
    if g&2: v[2],v[3]=v[3],v[2]
    return tuple(v)

@lru_cache(None)
def red(v):
    d=sum(v)
    ans=np.zeros(len(art[d]),dtype=np.int64)
    if v in idx: ans[idx[v]]=1; return ans
    j=next(j for j,x in enumerate(v) if x>j)
    base=inc(v,j,-j-1)
    for w in comp(j+1,5-j):
        if w[0]!=j+1: ans-=red(add(base,(0,)*j+w))
    return ans%P

@lru_cache(None)
def mulmat(d,v,g):
    return np.array([red(perm(add(u,v),g)) for u in art[d]])

@lru_cache(None)
def rem(L,k):
    # Z^k mod prod_{j in L}(Z-z_j).
    if not L: return ()
    if k<len(L): return ((k,zero,1),)
    out={}
    for e in range(1,len(L)+1):
        for J in it.combinations(L,e):
            for i,v,a in rem(L,k-e):
                key=i,tuple(x+int(j in J) for j,x in enumerate(v))
                out[key]=out.get(key,0)+(-1)**(e+1)*a
    return tuple((i,v,a) for (i,v),a in out.items() if a)

@lru_cache(None)
def blocks(d,k,j,l,L,g):
    out={}
    for i,v,a in rem(L,k):
        v=inc(v,j,l)
        A=mulmat(d,v,g)
        if i not in out: out[i]=a*A
        else: out[i]+=a*A
    return tuple((i,(A+32768)%P-32768) for i,A in out.items())

@lru_cache(None)
def expand(u,h):
    ans=[]
    for v in it.product(*(range(x+1) for x in u)):
        a=(-1)**sum(v)*math.prod(math.comb(x,y) for x,y in zip(u,v))
        ans.append((v+(h+sum(u)-sum(v),),a))
    return tuple(ans)

sgns=np.array([[(-1)**((g&chi).bit_count()) for g in range(4)]
               for chi in range(4)],dtype=np.int64)

src=r'''
#include <cstdint>
#include <vector>
#include <algorithm>
struct E {
 int n,r=0; std::vector<std::vector<int32_t>> piv;
 E(int n):n(n),piv(n){}
};
extern "C" void* make(int n){return new E(n);}
extern "C" void drop(E *e){delete e;}
extern "C" int push(E *E_,int32_t *a,int nr){
 const int p=65537;
 static std::vector<int> inv;
 if(inv.empty()){inv.resize(p);inv[1]=1;for(int i=2;i<p;i++)inv[i]=p-(int64_t)(p/i)*inv[p%i]%p;}
 int nc=E_->n;
 for(int r=0;r<nr && E_->r<nc;r++){
    int32_t *v=a+(int64_t)r*nc; int e=nc;
    while(e && !v[e-1]) --e;
    for(int i=0;i<e;i++){
       int f=v[i]; if(f>32768) f-=p; if(f< -32768) f+=p;
       if(!f){v[i]=0;continue;}
       auto &w=E_->piv[i];
       if(w.empty()){
          int g=inv[f<0?f+p:f]; w.resize(e-i);
          for(int j=i;j<e;j++){
             int z=(int64_t)v[j]*g%p;
             w[j-i]=z>32768?z-p:(z< -32768?z+p:z);
          }
          ++E_->r; break;
       }
       int b=i+(int)w.size();
       for(int j=i+1;j<b;j++){
           int s=v[j]-f*w[j-i]+32768;
           v[j]=(s&65535)-32768-(s>>16);
       }
       v[i]=0; if(b>e)e=b;
    }
 }
 return E_->r;
}
'''

def check(t,b,c,null):
    # Remove the regular sequence p_1,...,p_5 in the classical Koszul complex.
    # In its Artin quotient, take the remaining slot sources modulo ker(mark).
    # In eta_j=Y-y_j, omega_j=W-w_j, a light monomial of unlit set L
    # leaves exactly the monic relation prod_{j in L}(Z-z_j)=0.
    full=width=0
    data={}
    for v,w in it.product(comp(b,5),comp(c,5)):
        orbit=[(perm(v,g),perm(w,g)) for g in range(4)]
        rep=min(orbit)
        if rep!=(v,w): continue
        L=tuple(j for j in range(5) if not v[j]+w[j])
        off={}
        n=0
        for e in range(min(t,len(L))):
            off[e]=width+n
            n+=len(art[t-1-e])
        width+=n; full+=len(set(orbit))*n
        for key in set(orbit):
            unlit=tuple(j for j in range(5) if not key[0][j]+key[1][j])
            data[key]=(off,unlit,[g for g,vv in enumerate(orbit) if vv==key])
    spaces=[lib.make(width) for _ in range(4)]
    ranks=[0]*4

    def emit(d,u,w,terms):
        A=np.zeros((4,len(art[d]),width),dtype=np.int64)
        for k,h,s,j,l,aa,dd,sign in terms:
            for (v,x),(f,y) in it.product(expand(inc(u,j,aa),h),expand(inc(w,j,dd),s)):
                off,L,gs=data[v,f]
                for g in gs:
                    for e,M in blocks(d,k-1,j,l,L,g):
                        a=off[e]
                        A[g,:,a:a+M.shape[1]]+=sign*x*y*M
        for chi in range(4):
            B=A[0]+sgns[chi,1]*A[1]+sgns[chi,2]*A[2]+sgns[chi,3]*A[3]
            B=np.ascontiguousarray(B%P,dtype=np.int32)
            ranks[chi]=lib.push(spaces[chi],B,len(B))

    @lru_cache(None)
    def light(b,c):
        return [(u,w) for u,w in it.product(comp(b,4),comp(c,4))
                if (u,w)==min((perm(u,g),perm(w,g)) for g in range(4))]

    try:
        # Project away the five basis slots of the pure regular sequence.
        for k in range(1,min(5,t)+1):
            for u,w in light(b,c):
                emit(t-k,u,w,[(k,0,0,0,0,0,0,1)])
        slots=[(k,h,s) for k,h,s in it.product(range(1,min(5,t)+1),range(b+1),range(c+1))
               if h+s]
        for (k,h,s),(l,a,f) in it.combinations(slots,2):
            if k+l>t or h+a>b or s+f>c: continue
            terms=[(k,h,s,j,l,a,f,1) for j in range(4)]
            terms.extend((l,a,f,j,k,h,s,-1) for j in range(4))
            for u,w in light(b-h-a,c-s-f):
                emit(t-k-l,u,w,terms)
    finally:
        for sp in spaces: lib.drop(sp)
    lower=len(art[t])*len(comp(b,4))*len(comp(c,4))-null
    return full,ranks,full-sum(ranks),lower,full-sum(ranks)-lower

with tempfile.TemporaryDirectory() as td:
    path=os.path.join(td,"stream.so")
    cc=shutil.which("c++") or shutil.which("g++") or shutil.which("clang++")
    subprocess.run([cc,"-std=c++17","-O3","-shared","-fPIC","-x","c++","-","-o",path],
                   input=src,text=True,check=True)
    lib=ctypes.CDLL(path)
    lib.make.argtypes=[ctypes.c_int]; lib.make.restype=ctypes.c_void_p
    lib.drop.argtypes=[ctypes.c_void_p]; lib.drop.restype=None
    lib.push.argtypes=[ctypes.c_void_p,np.ctypeslib.ndpointer(np.int32,flags="C_CONTIGUOUS"),
                       ctypes.c_int]
    lib.push.restype=ctypes.c_int
    start=time.monotonic()
    weights=[(b,c) for b in range(3) for c in range(b+1)]
    for t in (4,5,6,7,8,9,10):
        for i,(b,c) in enumerate(weights):
            if t==4 and i not in (2,5): continue
            if time.monotonic()-start>235: break
            rr=check(t,b,c,nulls[t][i])
            print((t,b,c),"marked quotient, four projected ranks, residual, image, gap:",
                  rr,"elapsed",round(time.monotonic()-start,1),flush=True)
            assert rr[-1]>=0 and (t!=4 or rr[-1]==0)
        if time.monotonic()-start>235: break
```
