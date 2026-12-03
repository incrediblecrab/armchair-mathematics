```python
from functools import cache
from itertools import product, accumulate
from collections import Counter
from pathlib import Path
from tempfile import TemporaryDirectory
from math import comb
import ctypes as ct
import shutil, subprocess, time
import numpy as np

start = time.monotonic()

@cache
def parts(n, cap=13):
    return ((),) if not n else tuple((x,)+v for x in range(min(n,cap),0,-1)
                                     for v in parts(n-x,x))

@cache
def dom(a,m):
    return all(x>=y for x,y in zip(accumulate(a+(0,)*len(m)),accumulate(m)))

@cache
def cells(a):
    return {(i,j):(x-j-1,1+sum(y>j for y in a[i+1:]))
            for i,x in enumerate(a) for j in range(x)}

@cache
def strips(a,h):
    return tuple(tuple(x for x in u if x) for u in product(*(
        range(y,x+1) for x,y in zip(a,a[1:]+(0,)))) if sum(a)-sum(u)==h)

@cache
def factors(a,v):
    A,V=cells(a),cells(v)
    e=Counter(A.values())
    e.subtract(V.values())
    new=A.keys()-V.keys()
    rows={i for i,j in new}
    cols={j for i,j in new}
    for s in V:
        if s[0] in rows and s[1] not in cols:
            x,y=A[s]; z,w=V[s]
            e[x,y]-=1; e[x+1,y-1]+=1
            e[z,w]+=1; e[z+1,w-1]-=1
    assert not e[0,0]
    return tuple((x,y,p) for (x,y),p in e.items() if p)

def safe(z):
    if z.dtype!=object and max(abs(int(z.min())),abs(int(z.max())))>=2**61:
        return z.astype(object)
    return z

def shift(z,x,y,sign):
    if x>=z.shape[0] or y>=z.shape[1]: return z
    z=safe(z)
    dst=z[x:,y:]
    src=z[:z.shape[0]-x,:z.shape[1]-y]
    if sign==1: dst+=src
    else: dst-=src
    return z

def ratio(z,fac):
    for x,y,p in sorted(fac,key=lambda v:-v[2]):
        for _ in range(abs(p)):
            if p>0: z=shift(z,x,y,-1)
            else:
                u,v=x,y
                while u<z.shape[0] and v<z.shape[1]:
                    z=shift(z,u,v,1)
                    u*=2; v*=2
    return z

J={((),()):np.ones((1,1),dtype=np.int64)}
F={((),()):[[1]]}
norms={((),()):1}
for n in range(1,14):
    ps=parts(n)
    H={}
    for a in ps:
        Q=sum(x for x,y in cells(a).values())
        T=sum(y for x,y in cells(a).values())
        fac0=tuple((0,y,-p) for (x,y),p in Counter(cells(a).values()).items() if x==0)
        for m in ps:
            if not dom(a,m): continue
            z=np.zeros((Q+1,T+1),dtype=np.int64)
            for v in strips(a,m[-1]):
                old=J.get((v,m[:-1]))
                if old is None: continue
                term=np.zeros_like(z,dtype=old.dtype)
                term[:old.shape[0],:old.shape[1]]=old
                z=safe(z)+safe(ratio(term,factors(a,v)))
            J[a,m]=z
            h=ratio(z[:1].copy(),fac0)[0].tolist()
            while h and not h[-1]: h.pop()
            H[a,m]=h
        assert H[a,a]==[1]
    bound={}
    for a in ps:
        for j,m in enumerate(ps):
            if (a,m) not in H: continue
            bound[a,m]=sum(abs(int(x)) for x in J[a,m].flat)+sum(
                bound[a,v]*sum(map(abs,H[v,m])) for v in ps[:j]
                if (a,v) in bound and (v,m) in H)
    w=max(bound.values()).bit_length()+2
    mask=(1<<w)-1; half=1<<(w-1)
    def pack(row):
        return sum(int(x)<<(w*i) for i,x in enumerate(row) if x)
    def unpack(x):
        ans=[]
        while x:
            d=((x+half)&mask)-half
            ans.append(d); x=(x-d)>>w
        return ans
    Hp={key:pack(h) for key,h in H.items()}
    for a in ps:
        row={}
        for m in ps:
            if (a,m) not in H: continue
            g=[pack(x) for x in J[a,m]]
            for v,old in row.items():
                h=Hp.get((v,m),0)
                if h: g=[x-h*y for x,y in zip(g,old)]
            row[m]=g
            f=[unpack(x) for x in g]
            norms[a,m]=sum(sum(map(abs,x)) for x in f)
            assert norms[a,m]<=bound[a,m]
            F[a,m]=f
del J
print("Exact F entries rebuilt:",len(F),"elapsed",round(time.monotonic()-start,1),flush=True)

M=max(norms.values())
w=(M+2**13*M*M).bit_length()+1
@cache
def enc(a,m):
    return tuple(sum(x<<(w*j) for j,x in enumerate(row) if x) for row in F[a,m])

def verify(a,m,r):
    b=a[r-1]
    assert m[r-1]>=b
    u=tuple(x-b for x in a[:r] if x>b)
    v=tuple(x-b for x in m[:r] if x>b)
    f,g=enc(u,v),enc(a[r:],m[r:])
    z=[0]*(len(f)+len(g)-1)
    for i,x in enumerate(f):
        for j,y in enumerate(g): z[i+j]+=x*y
    for i in range(r):
        for j in range(b):
            A,B=cells(a)[i,j]
            old=z; z=old+[0]*A
            for h,x in enumerate(old): z[h+A]-=x<<(w*B)
    assert tuple(z)==enc(a,m),(a,m,r)

counts=Counter()
remaining=[]
for a,m in F:
    rs=[r for r in range(1,len(a)+1) if sum(a[:r])==sum(m[:r])]
    for r in rs:
        verify(a,m,r)
        counts[sum(a)]+=1
    if sum(a)==13 and len(a)>1 and not rs:
        remaining.append((a,m))
print("Bivariate split identities by size:",sorted(counts.items()),"total",sum(counts.values()),flush=True)
print("Remaining:",len(remaining),"norm maximum:",M,"split packing width:",w,flush=True)
enc.cache_clear()

# Compute entire sample polynomials by 13 prefix sums. Ring arithmetic is
# modulo 2^256, with a Python-integer proof of signed uniqueness per pair.
cpp=r'''
#include <cstdint>
#include <vector>
#include <algorithm>
using u128=__uint128_t;
struct Z {
    u128 l=0,h=0;
    Z& operator+=(const Z& b){
        u128 v=l+b.l; h+=b.h+(v<l); l=v; return *this;
    }
    Z& operator-=(const Z& b){
        u128 v=l-b.l; h-=b.h+(l<b.l); l=v; return *this;
    }
    bool neg() const {return h>>127;}
    bool nz() const {return l||h;}
};
extern "C" int cert(int Q,int T,const int64_t* f,int64_t* cnt,int64_t* bad){
    constexpr int n=13,p=n-1;
    int L=std::max(0,T-n),K=L+2+p;
    std::vector<std::vector<Z>> poly(K+1);
    auto fail=[&](int code,int k,int d,int i,int x,int y){
        bad[0]=k; bad[1]=d; bad[2]=i; bad[3]=x; bad[4]=y; return code;
    };
    for(int k=1;k<=K;++k){
        int N=Q*k+T,D=Q*k+L;
        auto& z=poly[k]; z.resize(N+n+1);
        for(int a=0;a<=Q;++a)for(int j=0;j<=T;++j){
            int64_t v=f[a*(T+1)+j];
            if(v)z[a*k+j]+=Z{(u128)v,v<0?~(u128)0:(u128)0};
        }
        for(int j=0;j<n;++j){
            Z sum;
            for(auto& x:z){sum+=x;x=sum;}
        }
        for(int d=D+1;d<=N+n;++d)
            if(z[d].nz())return fail(1,k,d,-1,-1,-1);
        ++cnt[0];
        if(k<=L)for(int d=0;d<=D;++d){
            ++cnt[1];
            if(z[d].neg())return fail(2,k,d,-1,-1,-1);
        }
    }
    for(int s=0;s<=L;++s){
        ++cnt[2];
        if(poly[L+1][Q*(L+1)+s].neg())
            return fail(3,L+1,Q*(L+1)+s,Q,s,0);
    }
    for(int i=0;i<Q;++i){
        for(int s=0;s<=L;++s){
            ++cnt[3];
            Z line[n];
            for(int j=0;j<=p;++j){int k=L+1+j;line[j]=poly[k][i*k+s];}
            for(int b=0;b<=p;++b){
                ++cnt[4];
                if(line[0].neg())return fail(4,L+1+b,i*(L+1+b)+s,i,s,b);
                for(int j=0;j<p-b;++j){Z v=line[j+1];v-=line[j];line[j]=v;}
            }
        }
        ++cnt[5];
        Z g[n][n];
        for(int u=0;u<=p;++u){
            for(int v=0;v<=p-u;++v){
                int k=L+2+u+v;
                g[u][v]=poly[k][i*k+L+1+u];
            }
            for(int b=1;b<=p-u;++b)
                for(int v=p-u;v>=b;--v)g[u][v]-=g[u][v-1];
        }
        for(int b=0;b<=p;++b){
            for(int a=1;a<=p-b;++a)
                for(int u=p-b;u>=a;--u)g[u][b]-=g[u-1][b];
            for(int a=0;a<=p-b;++a){
                ++cnt[6];
                if(g[a][b].neg()){
                    int k=L+2+a+b;
                    return fail(5,k,i*k+L+1+a,i,a,b);
                }
            }
        }
    }
    return 0;
}
'''
compiler=shutil.which("g++") or shutil.which("clang++")
assert compiler, "no C++ compiler for lattice worker"
with TemporaryDirectory(dir=".") as tmp:
    src=Path(tmp)/"lattice.cpp"; lib=Path(tmp)/"lattice.so"
    src.write_text(cpp)
    subprocess.run([compiler,"-std=c++17","-O3","-shared","-fPIC",str(src),"-o",str(lib)],check=True)
    cert=ct.CDLL(str(lib.resolve())).cert
    ptr=np.ctypeslib.ndpointer(dtype=np.int64,flags="C_CONTIGUOUS")
    cert.argtypes=[ct.c_int,ct.c_int,ptr,ptr,ptr]
    cert.restype=ct.c_int
    total=np.zeros(7,dtype=np.int64)
    maxbits=0
    complete=Counter()
    for a,m in sorted(remaining,key=lambda key:(key[0][0],key)):
        f=F[a,m]
        Q=len(f)-1; T=max(map(len,f))-1
        L=max(0,T-13); K=L+14
        # Absolute bound for each prefix sum and every mixed difference.
        dmax=Q*K+T+13
        bits=(norms[a,m]*comb(dmax+12,12)*2**12).bit_length()
        maxbits=max(maxbits,bits)
        assert bits<=255 and max(abs(x) for row in f for x in row)<2**63
        arr=np.zeros((Q+1,T+1),dtype=np.int64)
        for j,row in enumerate(f):arr[j,:len(row)]=row
        bad=np.zeros(5,dtype=np.int64); cnt=np.zeros(7,dtype=np.int64)
        code=cert(Q,T,arr,cnt,bad)
        if code:
            k,d,i,u,v=map(int,bad)
            def value(k,d):
                return sum(x*comb(d-j-a0*k+12,12)
                           for a0,row in enumerate(f) for j,x in enumerate(row)
                           if x and j+a0*k<=d)
            newton=None
            if code==4:
                newton=sum((-1)**(v-j)*comb(v,j)*value(L+1+j,i*(L+1+j)+u)
                           for j in range(v+1))
            if code==5:
                newton=sum((-1)**(u+v-x-y)*comb(u,x)*comb(v,y)*
                           value(L+2+x+y,i*(L+2+x+y)+L+1+x)
                           for x in range(u+1) for y in range(v+1))
            print("Failure code, pair, parameters, actual A, Newton:",code,a,m,bad.tolist(),
                  value(k,d),newton,flush=True)
            break
        total+=cnt
        complete[a[0]]+=1
    print("Certified pairs by first part:",sorted(complete.items()),"total",sum(complete.values()))
    print("Sample polynomials, small-k degrees, exterior offsets, lines, line differences, quadrants, mixed differences:",
          total.tolist(),"maximum rigorous magnitude bits:",maxbits)
    print("Elapsed seconds:",round(time.monotonic()-start,1))
```
