```python
import ctypes
import math
import subprocess
import sys
import tempfile
import time
from pathlib import Path

import numpy as np
from sympy import isprime

N = 800
start = time.monotonic()
tmp = tempfile.TemporaryDirectory(prefix="lis-growth-")
base = Path(tmp.name)
cpp = r'''
#include <algorithm>
#include <cstdint>
#include <vector>
using U=uint32_t; using W=uint64_t; using V=std::vector<U>;
static U p, neginv, one, roots[2048], invroots[2048], scale[12], a[2048], b[2048];
static inline U add(U x,U y){U z=x+y;return z>=p?z-p:z;}
static inline U sub(U x,U y){return x>=y?x-y:x+p-y;}
static inline U mul(U x,U y){
    W t=W(x)*y; U m=U(t)*neginv; U v=(t+W(m)*p)>>32; return v>=p?v-p:v;
}
static U enc(U x){return (W(x)<<32)%p;}
static U pw(U x,int e){U z=one;while(e){if(e&1)z=mul(z,x);x=mul(x,x);e>>=1;}return z;}
static void forward(U *x,int n){
    for(int h=n/2;h;h/=2)for(int j=0;j<n;j+=2*h)for(int i=0;i<h;i++){
        U u=x[j+i],v=x[j+i+h];x[j+i]=add(u,v);x[j+i+h]=mul(sub(u,v),roots[h+i]);
    }
}
static void backward(U *x,int n){
    for(int h=1;h<n;h*=2)for(int j=0;j<n;j+=2*h)for(int i=0;i<h;i++){
        U u=x[j+i],v=mul(x[j+i+h],invroots[h+i]);x[j+i]=add(u,v);x[j+i+h]=sub(u,v);
    }
}
static V prod(const V& x,const V& y,int l){
    int nx=std::min(l,int(x.size())),ny=std::min(l,int(y.size()));
    V z(l);
    if(!nx||!ny)return z;
    if(l<=32 || std::min(nx,ny)<=4){
        for(int i=0;i<nx;i++)for(int j=0;j<std::min(ny,l-i);j++)
            z[i+j]=add(z[i+j],mul(x[i],y[j]));
        return z;
    }
    int s=1,e=0;while(s<nx+ny-1){s*=2;e++;}
    std::copy_n(x.data(),nx,a);std::fill(a+nx,a+s,0);forward(a,s);
    if(&x==&y){for(int i=0;i<s;i++)a[i]=mul(a[i],a[i]);}
    else{
        std::copy_n(y.data(),ny,b);std::fill(b+ny,b+s,0);forward(b,s);
        for(int i=0;i<s;i++)a[i]=mul(a[i],b[i]);
    }
    backward(a,s);
    for(int i=0;i<std::min(l,nx+ny-1);i++)z[i]=mul(a[i],scale[e]);
    return z;
}
extern "C" int run(int N,U P,U omega,U *out){
    if(2*(N+1)>2048 || P>=(1u<<30))return 1;
    p=P; U t=1;for(int j=0;j<5;j++)t*=2-p*t;neginv=0-t;
    one=enc(1); U w=enc(omega),iw=pw(w,p-2);
    if(pw(w,1024)!=p-one)return 2;
    scale[0]=one;
    for(int h=1,e=1;h<=1024;h*=2,e++){
        U u=pw(w,1024/h),v=pw(iw,1024/h);roots[h]=invroots[h]=one;
        for(int j=1;j<h;j++){roots[h+j]=mul(roots[h+j-1],u);invroots[h+j]=mul(invroots[h+j-1],v);}
        scale[e]=mul(scale[e-1],enc((p+1)/2));
    }
    V num(N+1),fac(N+1,one),inv(N+1,one),f(N+1),fac2(N+1);
    for(int i=1;i<=N;i++){num[i]=add(num[i-1],one);fac[i]=mul(fac[i-1],num[i]);}
    inv[N]=pw(fac[N],p-2);
    for(int i=N;i;i--)inv[i-1]=mul(inv[i],num[i]);
    for(int i=0;i<=N;i++){fac2[i]=mul(fac[i],fac[i]);f[i]=mul(inv[i],inv[i]);}
    V old(N+1),h(N);old[0]=one;
    for(int j=0;j<N;j++){
        U x=mul(num[j+1],f[j+1]);for(int i=1;i<=j;i++)x=sub(x,mul(f[i],h[j-i]));h[j]=x;
    }
    // beta_k(t)=t^k h_k(t^2); z h_{k+1}=k h_k/(1-z^k h_k^2)-h_{k-1}.
    std::vector<V> squares(N+1);
    for(int k=1;k<=N;k++){
        int l=N-k+1;V c=prod(h,h,l),u=h,power=c;
        for(int s=k;s<l;s*=2){
            V d=prod(power,u,l-s);
            for(int j=0;j<l-s;j++)u[s+j]=add(u[s+j],d[j]);
            if(2*s<l)power=prod(power,power,l-2*s);
        }
        if(mul(num[k],u[0])!=old[0])return 3;
        V next(l-1);
        for(int j=1;j<l;j++)next[j-1]=sub(mul(num[k],u[j]),old[j]);
        old.swap(h);h.swap(next);squares[k].swap(c);
    }
    // F_k=sum u_k(n) z^n/(n!)^2; T_k=F_{k-1}/F_k=(1-z^k h_k^2)T_{k+1}.
    V F=inv,v;
    for(int k=N;k;k--){
        int l=N-k+1;const V& c=squares[k];V nv=c;
        for(int j=0;j<int(v.size());j++)nv[j+1]=add(nv[j+1],v[j]);
        if(l>k+1){
            V d=prod(c,v,l-k-1);
            for(int j=0;j<int(d.size());j++)nv[k+1+j]=sub(nv[k+1+j],d[j]);
        }
        v.swap(nv);V d=prod(v,F,l);
        for(int j=0;j<l;j++){
            int n=k+j;out[n*(n-1)/2+k-1]=mul(mul(fac2[n],d[j]),1);
            F[n]=sub(F[n],d[j]);
        }
    }
    if(F[0]!=one || std::any_of(F.begin()+1,F.end(),[](U x){return x!=0;}))return 4;
    return 0;
}
'''
(base/"extract.cpp").write_text(cpp)
subprocess.run(["c++","-std=c++17","-O3","-shared","-fPIC",str(base/"extract.cpp"),
                "-o",str(base/"extract.so")],check=True)
run = ctypes.CDLL(str(base/"extract.so")).run
run.argtypes = [ctypes.c_int,ctypes.c_uint32,ctypes.c_uint32,
                np.ctypeslib.ndpointer(np.uint32,flags="C_CONTIGUOUS")]
run.restype = ctypes.c_int
primes, omegas, prefix = [], [], [1]
target = math.factorial(N)
for j in range((2**30-2)//2048,1,-1):
    p = j*2048+1
    if not isprime(p):
        continue
    a = 2
    while pow(a,(p-1)//2,p) == 1: a += 1
    omegas.append(pow(a,(p-1)//2048,p))
    primes.append(p)
    prefix.append(prefix[-1]*p)
    if prefix[-1]>target: break

def hook_row(n):
    row = [0]*(n+2)
    def visit(rem,part):
        if not rem:
            hooks = math.prod(v-j+sum(w>j for w in part[i+1:])
                              for i,v in enumerate(part) for j in range(v))
            row[part[0]] += (math.factorial(n)//hooks)**2
        else:
            for v in range(1,min(rem,part[-1] if part else rem)+1):
                visit(rem-v,part+(v,))
    visit(n,())
    return row

anchors = {n:hook_row(n) for n in range(1,21)}
res = np.empty((len(primes),N*(N+1)//2),dtype=np.uint32)
for i,(p,w) in enumerate(zip(primes,omegas)):
    status = run(N,p,w,res[i])
    assert status==0,(i,p,status)
    if i==0:
        for n,row in anchors.items():
            off=n*(n-1)//2
            assert res[0,off:off+n].tolist()==[x%p for x in row[1:-1]],n
    if (i+1)%40==0 or i==0:
        print("CRT primes",i+1,"/",len(primes),"elapsed",round(time.monotonic()-start,2),flush=True)
    if time.monotonic()-start>160: break
used=i+1
limit=max(n for n in range(1,N+1) if math.factorial(n)<prefix[used])
print("exact reconstruction possible through",limit,flush=True)

from bisect import bisect_right
from functools import lru_cache

@lru_cache(None)
def crt_params(m):
    M=prefix[m]
    weights=np.array([pow(M//p,-1,p) for p in primes[:m]],dtype=np.uint64)[:,None]
    layers=[]
    f=primes[:m]
    while len(f)>1:
        layers.append(f)
        f=[f[j]*f[j+1] if j+1<len(f) else f[j] for j in range(0,len(f),2)]
    return weights,layers
pcol=np.array(primes,dtype=np.uint64)[:,None]
def row_at(n):
    m=bisect_right(prefix,math.factorial(n))
    w,layers=crt_params(m)
    offset=n*(n-1)//2
    v=((res[:m,offset:offset+n].astype(np.uint64)*w)%pcol[:m]).tolist()
    for f in layers:
        vv=[[x*f[j+1]+y*f[j] for x,y in zip(v[j],v[j+1])]
            for j in range(0,len(f)-1,2)]
        if len(f)%2: vv.append(v[-1])
        v=vv
    row=[0]+[x%prefix[m] for x in v[0]]+[0]
    assert sum(row)==math.factorial(n) and min(row[1:-1])>0
    assert row[1]==row[n]==1
    if n>=2: assert row[n-1]==(n-1)**2
    if n in anchors: assert row==anchors[n]
    return row

# Dyadic enclosures for t_k=1/R_k. All comparisons, including filters,
# are integer cross-products; overlapping growth intervals use the exact stencil.
D=1<<112
cut=(3*D-math.isqrt(5*D*D)-1)//2
def local(row,k,d,radius):
    n=len(row)-2
    v=[row[i] if 1<=i<=n else 0 for i in range(k-radius-d,k+radius+d+1)]
    for _ in range(d): v=[b*b-a*c for a,b,c in zip(v,v[1:],v[2:])]
    return v
def growth(row,k,d):
    v=local(row,k,d,2)
    u,c,w=[b*b-a*z for a,b,z in zip(v,v[1:],v[2:])]
    return (c*c-u*w)*v[1]*v[3],u*w*c,v
def is_protected(row,k,d):
    a,b,c=local(row,k,d,1)
    x,y=b*b,a*c
    return x>=2*y and (x-2*y)*(x-y)>=y*y

best=None
depths=[]
total=0
misses=[]
milestones={80,220,300,400,500,600,700,800,limit}
for n in range(1,limit+1):
    row=row_at(n)
    lo=[0]*(n+2);hi=lo.copy()
    for k in range(2,n):
        x=row[k]*row[k]
        lo[k],rem=divmod(D*row[k-1]*row[k+1],x)
        hi[k]=lo[k]+bool(rem)
    d=0
    while True:
        bad=[k for k in range(2,n) if hi[k]>=D]
        for k in bad:
            v=local(row,k,d,1)
            gap=v[1]**2-v[0]*v[2]
            print("sign requiring exact fallback",n,k,d+1,"sign",(gap>0)-(gap<0),flush=True)
            if gap<=0: raise ArithmeticError(("nonpositive entry",n,k,d+1))
        if bad: raise ArithmeticError("increase interval precision")
        active=[k for k in range(2,n) if lo[k]>cut or
                (hi[k]>cut and not is_protected(row,k,d))]
        if not active: break
        nl=[0]*(n+2);nh=nl.copy()
        for k in range(2,n):
            x,y=lo[k],hi[k]
            nl[k]=(x*x*(D-hi[k-1])*(D-hi[k+1]))//(D*(D-x)**2)
            num=y*y*(D-lo[k-1])*(D-lo[k+1])
            den=D*(D-y)**2
            nh[k]=(num+den-1)//den
        if max(nh)>=D:
            for k in range(2,n):
                if nh[k]>=D:
                    v=local(row,k,d+1,1)
                    gap=v[1]**2-v[0]*v[2]
                    print("two-step sign fallback",n,k,d+2,"sign",(gap>0)-(gap<0),flush=True)
                    if gap<=0: raise ArithmeticError(("nonpositive entry",n,k,d+2))
            raise ArithmeticError("increase interval precision")
        for k in active:
            total+=1
            gnum=(D-nh[k])*lo[k];gden=nh[k]*(D-lo[k])
            if best is not None and gnum*best[1]>best[0]*gden and 2*gnum>=3*gden:
                continue
            p,q,v=growth(row,k,d)
            assert p>0 and q>0
            if 2*p<3*q:
                misses.append((n,k,d))
                if len(misses)<=8: print("growth below 3/2",n,k,d,10**9*p//q,flush=True)
            if best is None or p*best[1]<best[0]*q:
                g=math.gcd(p,q)
                best=(p//g,q//g,n,k,d,v)
        lo,hi=nl,nh
        d+=1
    if not depths or depths[-1][2]!=d: depths.append([n,n,d])
    else: depths[-1][1]=n
    if n in milestones:
        p,q,bn,k,bd,v=best
        print("through",n,"site-steps",total,"misses",len(misses),
              "minimizer",(bn,k,bd),"floor(1e9 G)",10**9*p//q,
              "local",v if max(v).bit_length()<1000 else "rebuild by stencil",
              "exact G",(p,q) if p.bit_length()<1500 else "rebuild by stencil",
              "depth ranges",depths,"elapsed",round(time.monotonic()-start,2),flush=True)
    if time.monotonic()-start>283:
        print("time stop after complete row",n,"best",best[2:5],"depth ranges",depths,flush=True)
        break
tmp.cleanup()
```
