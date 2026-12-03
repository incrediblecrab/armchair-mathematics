```python
import ctypes, itertools as it, math, os, shutil, subprocess, tempfile
from functools import cache
import numpy as np

p = 65537
zero = (0,)*5

@cache
def comp(d,n):
    if n==1: return ((d,),)
    return tuple((i,)+u for i in range(d+1) for u in comp(d-i,n-1))

def inc(u,j,k):
    return u[:j]+(u[j]+k,)+u[j+1:] if k else u

@cache
def perm(v,g):
    v=list(v)
    if g&1: v[0],v[1]=v[1],v[0]
    if g&2: v[2],v[3]=v[3],v[2]
    return tuple(v)

art = [[u for u in comp(d,5) if all(x<=j for j,x in enumerate(u))]
       for d in range(11)]
idx = {u:i for ls in art for i,u in enumerate(ls)}

@cache
def red(v):
    row=np.zeros(len(art[sum(v)]),dtype=np.int64)
    if v in idx:
        row[idx[v]]=1
    else:
        j=next(j for j,x in enumerate(v) if x>j)
        base=inc(v,j,-j-1)
        for w in comp(j+1,5-j):
            if w[0]!=j+1:
                row-=red(tuple(x+y for x,y in zip(base,(0,)*j+w)))
    return row%p

@cache
def mon(d,v,g):
    return np.array([red(perm(tuple(x+y for x,y in zip(u,v)),g)) for u in art[d]])

@cache
def rem(L,k):
    if not L: return ()
    if k<len(L): return ((k,zero,1),)
    out={}
    for e in range(1,len(L)+1):
        for J in it.combinations(L,e):
            for i,v,a in rem(L,k-e):
                key=i,tuple(x+int(j in J) for j,x in enumerate(v))
                out[key]=out.get(key,0)+(-1)**(e+1)*a
    return tuple((i,v,a) for (i,v),a in out.items() if a)

@cache
def blocks(d,k,j,l,L,g):
    out={}
    for i,v,a in rem(L,k):
        A=mon(d,inc(v,j,l),g)
        if i not in out: out[i]=a*A
        else: out[i]+=a*A
    return tuple((i,A%p) for i,A in out.items())

@cache
def expand(u,h):
    return tuple((v+(h+sum(u)-sum(v),),
                  (-1)**sum(v)*math.prod(math.comb(x,y) for x,y in zip(u,v)))
                 for v in it.product(*(range(x+1) for x in u)))

@cache
def reps(b,c):
    return [(u,w) for u,w in it.product(comp(b,4),comp(c,4))
            if (u,w)==min((perm(u,g),perm(w,g)) for g in range(4))]

src=r'''
#include <cstdint>
#include <vector>
constexpr int p=65537;
struct E {
 int n,r=0,det=1; std::vector<std::vector<int>> piv;
 E(int n):n(n),piv(n){}
};
extern "C" E* make(int n){return new E(n);}
extern "C" int rankof(E* e){return e->r;}
extern "C" int minor(E* e){return e->det;}
extern "C" void drop(E* e){delete e;}
extern "C" void push(E* e,int32_t* a,int nr){
 static std::vector<int> inv;
 if(inv.empty()){inv.resize(p);inv[1]=1;for(int i=2;i<p;i++)inv[i]=p-(int64_t)(p/i)*inv[p%i]%p;}
 for(int r=0;r<nr && e->r<e->n;r++){
    int32_t *v=a+(int64_t)r*e->n; int end=e->n;
    while(end && !v[end-1]) --end;
    for(int i=0;i<end;i++){
       int f=v[i];
       if(f>32768) f-=p;
       if(f< -32768) f+=p;
       if(!f)continue;
       auto &w=e->piv[i];
       if(w.empty()){
          if(f<0)f+=p;
          e->det=(int64_t)e->det*f%p;
          int g=inv[f]; w.resize(end-i);
          for(int j=i;j<end;j++){
             int z=(int64_t)v[j]*g%p;
             w[j-i]=z>32768?z-p:(z< -32768?z+p:z);
          }
          ++e->r; break;
       }
       for(int j=i+1;j<i+(int)w.size();j++)v[j]=(v[j]-f*w[j-i])%p;
       v[i]=0; if(i+(int)w.size()>end)end=i+w.size();
    }
 }
}
'''

def push(e,A):
    lib.push(e,np.ascontiguousarray(A%p,dtype=np.int32),len(A))

def image(t,b,c):
    # Direct classical computation of I/(p_1,...,p_5) in the Artin basis.
    B,C=comp(b,4),comp(c,4)
    ib,ic={v:i for i,v in enumerate(B)},{v:i for i,v in enumerate(C)}
    n=len(art[t]); width=n*len(B)*len(C)
    e=lib.make(width)
    try:
        for k,h,s in it.product(range(1,min(5,t)+1),range(b+1),range(c+1)):
            if not h+s: continue
            for y,w in it.product(comp(b-h,4),comp(c-s,4)):
                A=np.zeros((len(art[t-k]),width),dtype=np.int64)
                for j in range(4):
                    i=(ib[inc(y,j,h)]*len(C)+ic[inc(w,j,s)])*n
                    A[:,i:i+n]+=mon(t-k,inc(zero,j,k),0)
                push(e,A)
        return lib.rankof(e),lib.minor(e)
    finally:
        lib.drop(e)

def relations(t,b,c):
    # T/(ker(mark)+(p_1,...,p_5)T), then the images of the pure basis
    # slots and classical Koszul relations. Only use symmetry at q=0.
    full=width=0
    data={}
    for v,w in it.product(comp(b,5),comp(c,5)):
        orbit=[(perm(v,g),perm(w,g)) for g in range(4)]
        if (v,w)!=min(orbit): continue
        L=tuple(j for j in range(5) if not v[j]+w[j])
        off={}
        n=0
        for e in range(min(t,len(L))):
            off[e]=width+n
            n+=len(art[t-1-e])
        width+=n; full+=len(set(orbit))*n
        for key in set(orbit):
            unlit=tuple(j for j in range(5) if not key[0][j]+key[1][j])
            data[key]=off,unlit,[g for g,vv in enumerate(orbit) if vv==key]
    spaces=[lib.make(width) for _ in range(4)]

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
            push(spaces[chi],sum((-1)**((g&chi).bit_count())*A[g] for g in range(4)))

    try:
        for k in range(1,min(t,5)+1):
            for u,w in reps(b,c):
                emit(t-k,u,w,[(k,0,0,0,0,0,0,1)])
        slots=[(k,h,s) for k,h,s in it.product(range(1,min(5,t)+1),range(b+1),range(c+1))
               if h+s]
        for (k,h,s),(l,a,f) in it.combinations(slots,2):
            if k+l>t or h+a>b or s+f>c: continue
            terms=[(k,h,s,j,l,a,f,1) for j in range(4)]
            terms.extend((l,a,f,j,k,h,s,-1) for j in range(4))
            for u,w in reps(b-h-a,c-s-f):
                emit(t-k-l,u,w,terms)
        return full,sum(lib.rankof(e) for e in spaces),tuple(lib.minor(e) for e in spaces)
    finally:
        for e in spaces: lib.drop(e)

with tempfile.TemporaryDirectory() as td:
    path=os.path.join(td,"rank.so")
    cc=shutil.which("c++") or shutil.which("g++") or shutil.which("clang++")
    subprocess.run([cc,"-O3","-std=c++17","-shared","-fPIC","-x","c++","-","-o",path],
                   input=src,text=True,check=True)
    lib=ctypes.CDLL(path)
    ptr=ctypes.c_void_p
    lib.make.argtypes=[ctypes.c_int]; lib.make.restype=ptr
    lib.drop.argtypes=[ptr]; lib.drop.restype=None
    for func in (lib.rankof,lib.minor):
        func.argtypes=[ptr]; func.restype=ctypes.c_int
    lib.push.argtypes=[ptr,np.ctypeslib.ndpointer(np.int32,flags="C_CONTIGUOUS"),ctypes.c_int]
    lib.push.restype=None
    print("t  dim(A/P)  dim(mark/Pmark)  relation-rank  image-rank  raw-rank  harmonic-dim",flush=True)
    for t in range(11):
        Q=K=B=0
        for b in range(3):
            for c in range(b+1):
                im,det=image(t,b,c)
                source,rel,dets=relations(t,b,c)
                assert source-rel==im,(t,b,c,source,rel,im)
                mult=1 if b==c else 2
                Q+=mult*source; K+=mult*rel; B+=mult*im
                if (t,b,c)==(4,2,2):
                    print("anchor (4,2,2):",source,rel,im,
                          "image pivot minor",det,"relation sector pivot minors",dets,flush=True)
        N=225*len(art[t]); null=N-B
        print(t,N,Q,K,B,225*math.comb(t+4,4)-null,null,flush=True)
```
