```python
from collections import Counter
from ctypes import CDLL, c_int, c_void_p
from functools import cache
from itertools import accumulate
from math import comb, factorial
from pathlib import Path
from tempfile import TemporaryDirectory
from time import monotonic
import shutil
import subprocess
import numpy as np

# Generate and certify each group in the same process; no files from earlier runs.
start = monotonic()

@cache
def parts(n, cap=15):
    if not n:
        return ((),)
    return tuple((a,)+b for a in range(min(n,cap),0,-1) for b in parts(n-a,a))

def ns(p):
    return sum(i*a for i,a in enumerate(p))

def N(p):
    return sum(a*(a-1)//2 for a in p)

@cache
def col(p,j):
    return sum(a>=j for a in p)

@cache
def horiz(p,v):
    return len(v)<=len(p) and all(a>=b>=c for a,b,c in
        zip(p,v+(0,)*(len(p)-len(v)),p[1:]+(0,)))

@cache
def pred(u,r):
    ans=[]
    for b in parts(sum(u)-r):
        if horiz(u,b):
            S={j for j in range(1,u[0]+1) if col(u,j)>col(b,j)}
            ans.append((b,tuple(col(u,j)-col(u,j+1) for j in S if j+1 not in S)))
    return ans

@cache
def cp(p):
    return Counter((a-j+1,col(p,j)-i-1)
                   for i,a in enumerate(p) for j in range(1,a+1))

@cache
def psi(p,v):
    e=Counter()
    for i,b in enumerate(v):
        if p[i]==b:
            continue
        for j in range(1,b+1):
            if col(v,j)==col(p,j):
                l=col(v,j)-i-1
                e[b-j,l+1]+=1
                e[b-j+1,l]-=1
                e[p[i]-j,l+1]-=1
                e[p[i]-j+1,l]+=1
    return e

def contains(p,b):
    return len(b)<=len(p) and all(x>=y for x,y in zip(p,b))

def dominates(p,u):
    return all(a>=b for a,b in zip(accumulate(p+(0,)*len(u)),accumulate(u)))

# Uniform l1 bound: super-fillings for J, followed by pairing against
# Q'_u in the complete basis via Kostka-Foulkes and Jacobi-Trudi.
bound=2**15*factorial(15)**3
nb=(bound.bit_length()+8)//8
bits=8*nb
half=1<<(bits-1)
biasbyte=half.to_bytes(nb,"little")

def mul(z,sh):
    for s in sh:
        z-=z<<s
    return z

def div(z,s):
    if not z:
        return 0
    a=abs(z)
    L=max(1,a.bit_length()-s+2)
    mask=(1<<L)-1
    u=-a & mask
    step=s
    while step<L:
        u=(u+(u<<step))&mask
        step*=2
    assert (u<<s)-u==a
    return -u if z>0 else u

def decode(z):
    count=(abs(z).bit_length()+bits-1)//bits+1
    raw=(z+int.from_bytes(biasbyte*count,"little")).to_bytes(nb*count,"little")
    a=[int.from_bytes(raw[i:i+nb],"little")-half for i in range(0,len(raw),nb)]
    while a and not a[-1]:
        a.pop()
    return a

U=parts(15)
P=[p for p in U if len(p)==4]

def compute(targets):
    stride=16+max(map(ns,targets))
    T=[tuple(b for b in parts(n) if any(contains(u,b) for u in targets))
       for n in range(16)]
    rows={():{():1}}

    @cache
    def scaled(v,h):
        if not h:
            return rows[v]
        data={}
        for r in range(1,h+1):
            prev=scaled(v,h-r)
            if not prev:
                continue
            sh=tuple(bits*stride*j for j in range(h-r+1,h))
            for u in T[sum(v)+h]:
                z=0
                for beta,phi in pred(u,r):
                    b=prev.get(beta)
                    if b:
                        z+=mul(b,(bits*j for j in phi))
                if z:
                    data[u]=data.get(u,0)+(mul(z,sh)<<(bits*stride*(h-r)))
        return data

    for n in range(1,16):
        earlier=[]
        for p in parts(n):
            if len(p)>(4 if n==15 else 3):
                continue
            v,h=p[:-1],p[-1]
            lead=cp(p).copy()
            lead.subtract(cp(v))
            lead.subtract((j,0) for j in range(1,h+1))
            summands=[(scaled(v,h),lead,1)]
            for eta in earlier:
                if horiz(eta,v):
                    e=cp(p).copy()
                    e.subtract(cp(eta))
                    e.update(psi(eta,v))
                    summands.append((rows[eta],e,-1))
            earlier.append(p)
            denom=Counter()
            weights=[]
            for src,e,sign in summands:
                w=Counter()
                for (i,j),m in e.items():
                    w[stride*i+j]+=m
                denom |= -w
                weights.append((src,w,sign))
            num={}
            for src,w,sign in weights:
                w.update(denom)
                assert min(w.values(),default=0)>=0
                sh=tuple(bits*j for j in w.elements())
                for u,z in src.items():
                    num[u]=num.get(u,0)+sign*mul(z,sh)
            den=tuple(bits*j for j in sorted(denom.elements(),reverse=True))
            row={}
            for u,z in num.items():
                if z:
                    assert dominates(p,u)
                    for s in den:
                        z=div(z,s)
                    row[u]=z
            rows[p]=row

    scaled.cache_clear()
    for p in P:
        for u in targets:
            z=rows[p].get(u,0)
            assert bool(z)==dominates(p,u)
            if not z:
                continue
            a=decode(z)
            assert len(a)<=stride*(N(p)+1)
            assert max(map(abs,a))<2**31
            b=np.zeros((N(p)+1,stride),dtype=np.int32)
            b.ravel()[:len(a)]=a
            M=15+ns(u)
            assert not b[:,M+1:].any() and b[-1,M]==-1
            if p==u:
                assert z==mul(1,(bits*(stride*(a-j)+col(p,j)-i)
                                 for i,a in enumerate(p) for j in range(1,a+1)))
            if u==(1,)*15:
                assert z==mul(1,(bits*j for j in range(1,16)))<<(bits*stride*N(p))
            yield p,u,np.ascontiguousarray(b[:,:M+1])

kernel=r"""
#include <algorithm>
#include <cstdint>
#include <vector>
using U = unsigned __int128;
struct Z { U lo,hi; };
static Z add(Z a,Z b) {
    U s=a.lo+b.lo;
    return {s,a.hi+b.hi+(s<a.lo)};
}
static Z sub(Z a,Z b) { return {a.lo-b.lo,a.hi-b.hi-(a.lo<b.lo)}; }
static int sign(Z a) { return (a.hi>>127) ? -1 : (a.lo || a.hi); }
struct Term {int i,j; Z v;};
extern "C" int check(const int32_t *a,int N,int M,int64_t *stats,int32_t *where) {
    const int H=N+1, slab=H*M;
    std::vector<Term> terms;
    for(int i=0;i<=N;i++) for(int j=0;j<=M;j++) {
        int32_t c=a[i*(M+1)+j];
        if(c) terms.push_back({i,j,{(U)(__int128)c,c<0?~(U)0:(U)0}});
    }
    std::vector<Z> v((M+15)*N+M+1), f(15*slab), g(15*15*H);
    for(int k=1;k<=M+15;k++) {
        int top=k*N+M;
        std::fill_n(v.begin(),top+1,Z{0,0});
        for(const auto &t:terms) {
            int d=k*t.i+t.j;
            v[d]=add(v[d],t.v);
        }
        for(int r=0;r<15;r++) {
            Z z{0,0};
            for(int d=0;d<=top;d++) v[d]=z=add(z,v[d]);
            if(sign(z)) {where[0]=k; where[1]=r+1; return 1;}
            --top;
        }
        if(v[top].lo!=1 || v[top].hi!=0) {where[0]=k; return 2;}
        bool started=false;
        for(int d=0;d<=top;d++) {
            int s=sign(v[d]);
            if(s<0) {where[0]=k; where[1]=d; return 3;}
            if(k<=M) {
                if(s) {++stats[1]; started=true;}
                else if(started) ++stats[2];
            }
        }
        if(k<=M) {++stats[0]; continue;}
        int e=k-M-1;
        for(int h=0;h<H;h++) {
            for(int s=0;s<M;s++) {
                int d=h*k+s;
                if(d<=top) f[e*slab+h*M+s]=v[d];
            }
            for(int x=0;x<=e;x++) {
                int y=e-x, d=h*k+M+x;
                if(d<=top) g[(x*15+y)*H+h]=v[d];
            }
        }
    }
    for(int r=1;r<=14;r++) for(int e=14;e>=r;e--)
        for(int j=0;j<slab;j++)
            f[e*slab+j]=sub(f[e*slab+j],f[(e-1)*slab+j]);
    for(int e=0;e<15;e++) for(int h=0;h<H;h++) for(int s=0;s<M;s++) {
        int z=sign(f[e*slab+h*M+s]);
        ++stats[4-z];
        if(z<0 && !where[2]) {
            where[2]=1; where[3]=h; where[4]=s; where[5]=e;
        }
    }
    for(int x=0;x<15;x++) for(int r=1;r<=14-x;r++)
        for(int y=14-x;y>=r;y--) for(int h=0;h<H;h++) {
            int i=(15*x+y)*H+h;
            g[i]=sub(g[i],g[i-H]);
        }
    for(int y=0;y<15;y++) for(int r=1;r<=14-y;r++)
        for(int x=14-y;x>=r;x--) for(int h=0;h<H;h++) {
            int i=(15*x+y)*H+h;
            g[i]=sub(g[i],g[i-15*H]);
        }
    for(int x=0;x<15;x++) for(int y=0;x+y<15;y++) for(int h=0;h<H;h++) {
        int z=sign(g[(15*x+y)*H+h]);
        ++stats[7-z];
        if(z<0 && !where[2]) {
            where[2]=2; where[3]=h; where[4]=x; where[5]=y;
        }
    }
    return 0;
}
"""

def exact_coefficient(b,k,d):
    return sum(int(b[i,j])*comb(d-k*int(i)-int(j)+14,14)
               for i,j in zip(*np.nonzero(b)) if k*int(i)+int(j)<=d)

def run(check):
    totals={h:Counter() for h in (1,2,3)}
    labels=("divisions","positive_coefficients","gaps","fixed_positive",
            "fixed_zero","fixed_negative","mixed_positive","mixed_zero","mixed_negative")
    ordered=sorted(U,key=ns)
    worst=0
    for g in range(0,len(ordered),24):
        for p,u,b in compute(ordered[g:g+24]):
            n,M=(s-1 for s in b.shape)
            # Absolute bound after 15 prefix sums and 14 differences, including
            # intermediate sums. The C++ kernel uses exact 256-bit arithmetic.
            limit=int(np.abs(b.astype(np.int64)).sum())*comb((M+15)*n+M+14,14)<<14
            worst=max(worst,limit.bit_length())
            assert limit<1<<255
            stats=np.zeros(9,dtype=np.int64)
            where=np.zeros(6,dtype=np.int32)
            code=check(b.ctypes.data,n,M,stats.ctypes.data,where.ctypes.data)
            if code==3:
                k,d=map(int,where[:2])
                print("candidate requiring independent verification",p,u,k,d,
                      exact_coefficient(b,k,d),flush=True)
                return
            assert code==0,(code,p,u,where.tolist())
            s=totals[p[-1]]
            if where[2] and not s["uncertified_entries"]:
                print("negative difference, NOT a witness",p,u,where[2:].tolist(),flush=True)
            s["uncertified_entries"]+=int(bool(where[2]))
            s["entries"]+=1
            s.update(dict(zip(labels,map(int,stats))))
            if (p,u)==((6,4,3,2),(4,3,3,2,2,1)):
                assert exact_coefficient(b,2,42)==463664115
                print("sample signs",int((b>0).sum()),int((b<0).sum()),
                      "M",M,"N",n,"k=2,d=42",exact_coefficient(b,2,42),flush=True)
        print("through group",g,"cumulative",dict(sum(totals.values(),Counter())),
              "seconds",round(monotonic()-start,1),flush=True)
    assert [totals[h]["entries"] for h in (1,2,3)]==[2023,832,216]
    print("by fourth part",{h:dict(s) for h,s in totals.items()},
          "worst bound bits",worst,flush=True)

with TemporaryDirectory(prefix="chamber15-",dir=".") as tmp:
    root=Path(tmp).resolve()
    src=root/"check.cpp"
    lib=root/"check.so"
    src.write_text(kernel)
    cc=shutil.which("c++") or shutil.which("g++") or shutil.which("clang++")
    assert cc,"C++ compiler unavailable"
    subprocess.run([cc,"-O3","-std=c++14","-shared","-fPIC",str(src),"-o",str(lib)],check=True)
    check=CDLL(str(lib)).check
    check.argtypes=[c_void_p,c_int,c_int,c_void_p,c_void_p]
    check.restype=c_int
    run(check)
```
