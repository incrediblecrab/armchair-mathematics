```python
import ctypes as ct
import subprocess
import tempfile
from pathlib import Path
from math import factorial, gcd
from time import monotonic
from sympy import isprime

src = r'''
#include <algorithm>
#include <cstdint>
#include <vector>
using U = uint32_t;
using V = std::vector<U>;
struct Field {
    U p;
    uint64_t reciprocal;
    U red(uint64_t x) const {
        uint64_t q = ((__uint128_t)x * reciprocal) >> 64;
        uint64_t y = x - q*p;
        return y >= p ? y-p : y;
    }
    U add(U x,U y) const { U z=x+y; return z>=p ? z-p : z; }
    U sub(U x,U y) const { return x>=y ? x-y : x+p-y; }
    U mul(U x,U y) const { return red(uint64_t(x)*y); }
    U pw(U x,U e) const {
        U v=1;
        while(e) { if(e&1) v=mul(v,x); x=mul(x,x); e>>=1; }
        return v;
    }
};
extern "C" int layer(int r,int s,int N,U prime,U root,U shift,U *out) {
    Field f{prime,UINT64_MAX/prime};
    int k=r-1, top=s+2*k-2, d=k*(s+k-1)-r, half=d/2+1, m=s/2;
    V roots(N), rev(N), scale(N), invscale(N);
    roots[0]=scale[0]=invscale[0]=1;
    U is=f.pw(shift,prime-2), iN=f.pw(N,prime-2);
    for(int j=1;j<N;j++) {
        roots[j]=f.mul(roots[j-1],root);
        scale[j]=f.mul(scale[j-1],shift);
        invscale[j]=f.mul(invscale[j-1],is);
        rev[j]=(rev[j>>1]>>1)|((j&1)*(N>>1));
    }
    auto fft=[&](V &v) {
        for(int j=0;j<N;j++) if(j<int(rev[j])) std::swap(v[j],v[rev[j]]);
        for(int h=1;h<N;h*=2) {
            int step=N/(2*h);
            for(int j=0;j<N;j+=2*h) for(int l=0;l<h;l++) {
                U a=v[j+l], b=f.mul(v[j+l+h],roots[l*step]);
                v[j+l]=f.add(a,b); v[j+l+h]=f.sub(a,b);
            }
        }
    };
    std::vector<V> C(top+1,V(N)), E(top+1,V(N)), vals(m+1,V(N));
    for(int n=1;n<=top;n++) {
        V &c=C[n], &e=E[n];
        c[0]=1;
        for(int h=1;h<n;h++) for(int j=h;j>=0;j--) {
            e[j]=f.red(uint64_t(n-h)*e[j]+(j?uint64_t(h)*e[j-1]:0)+c[j]);
            c[j]=f.red(uint64_t(n-h)*c[j]+(j?uint64_t(h)*c[j-1]:0));
        }
        for(int j=0;j<n;j++) { c[j]=f.mul(c[j],scale[j]); e[j]=f.mul(e[j],scale[j]); }
        fft(c);
        if(n>=s) fft(e);
    }
    V cur(top+1), old(top+1), du(top+1), od(top+1), corr(m+1);
    for(int z=0;z<N;z++) {
        for(int n=1;n<=top;n++) { cur[n]=C[n][z]; du[n]=(n>=s ? E[n][z] : 0); }
        std::fill(old.begin(),old.end(),0);
        std::fill(od.begin(),od.end(),0);
        std::fill(corr.begin(),corr.end(),0);
        U det=1, trace=0, prevInv=0, prevDer=0;
        for(int i=0;i<k;i++) {
            // cur[n] = L(t^n Q_i), where Q_i is monic orthogonal for the
            // s-shifted moments. du differentiates the whole expression.
            int j=s+i;
            U h=cur[j], dh=du[j];
            if(!h) return 1;
            U ih=f.pw(h,prime-2);
            det=f.mul(det,h);
            trace=f.add(trace,f.mul(dh,ih));
            for(int p=1;p<=m;p++)
                corr[p]=f.add(corr[p],f.mul(f.mul(cur[p],cur[s-p]),ih));
            if(i+1==k) break;
            U beta=f.mul(h,prevInv);
            U db=f.mul(f.sub(dh,f.mul(beta,prevDer)),prevInv);
            U alpha=f.mul(f.sub(cur[j+1],f.mul(beta,old[j])),ih);
            U da=f.mul(f.sub(f.sub(du[j+1],f.mul(alpha,dh)),
                             f.add(f.mul(db,old[j]),f.mul(beta,od[j]))),ih);
            for(int n=1;n<top-i;n++) {
                if(n>=s) od[n]=f.sub(du[n+1],f.add(
                    f.add(f.mul(alpha,du[n]),f.mul(da,cur[n])),
                    f.add(f.mul(beta,od[n]),f.mul(db,old[n]))));
                old[n]=f.sub(cur[n+1],f.add(f.mul(alpha,cur[n]),f.mul(beta,old[n])));
            }
            cur.swap(old); du.swap(od); prevInv=ih; prevDer=dh;
        }
        // p=0 stores the derivative before the P_0 border correction.
        for(int p=0;p<=m;p++) vals[p][z]=f.mul(det,f.sub(trace,corr[p]));
    }
    for(int p=0;p<=m;p++) {
        V &v=vals[p]; fft(v); std::reverse(v.begin()+1,v.end());
        for(int j=0;j<N;j++) v[j]=f.mul(f.mul(v[j],iN),invscale[j]);
        for(int j=0;j<half;j++) {
            if(v[j]!=v[d-j]) return 2;
            out[p*half+j]=v[j];
        }
        for(int j=d+1;j<N;j++) if(v[j]) return 3;
    }
    return 0;
}
'''

def primes_for_ntt():
    k = (2**30-2)//2048
    while k:
        p = 2048*k+1
        if isprime(p):
            g = 2
            while pow(g,(p-1)//2,p) == 1:
                g += 1
            yield p, pow(g,(p-1)//2048,p)
        k -= 1

primes = []
pg = primes_for_ntt()

def compute(lib,r,s):
    k = r-1
    D = k*(s+k-1)
    d, top = D-r, s+2*k-2
    N = 1 << d.bit_length()
    half, splits = d//2+1, s//2
    buf = (ct.c_uint32*((splits+1)*half))()
    # Bounds absolute original coefficients by the unsigned permutation sum
    # at x=a=b=1. This bound also covers the unbordered derivative separately.
    bound = factorial(r)*(top+1)**D
    acc, M, t = None, 1, 0
    while M <= 2*bound:
        if t==len(primes):
            primes.append(next(pg))
        p,w = primes[t]
        root = pow(w,2048//N,p)
        for shift in range(2,100):
            status=lib.layer(r,s,N,p,root,shift,buf)
            if status==0:
                break
            assert status==1, ("interpolation failure",status,r,s,p)
        else:
            raise RuntimeError(("no nonsingular evaluation coset",r,s,p))
        if acc is None:
            acc=list(buf)
        else:
            inv=pow(M,-1,p)
            acc=[x+M*(((y-x)%p*inv)%p) for x,y in zip(acc,buf)]
        M*=p
        t+=1
    acc=[x if x<=M//2 else x-M for x in acc]
    assert all(abs(x)<=bound for x in acc)
    return d,[acc[i:i+half] for i in range(0,len(acc),half)]

def scan(lib):
    start=monotonic()
    grand=[0,0,0]
    strong=(0,1,None)
    for r in range(3,21):
        counts=[0,0,0]
        principal=unequal=0
        least=None
        for s in sorted({2,4,8,2*r}):
            d,rows=compute(lib,r,s)
            base=rows[0]
            assert min(base)>0
            for p,co in enumerate(rows[1:],1):
                q=s-p
                principal+=int(p==q)
                unequal+=int(p!=q)
                if (r,p,q) == (3,1,1): assert co==[2,6]
                if (r,p,q) == (3,1,3): assert co==[480,5340,21318,40883]
                if (r,p,q) == (3,2,2): assert co==[516,5796,23314,44964]
                for u,v in enumerate(co):
                    counts[1+(v>0)-(v<0)] += 1 if 2*u==d else 2
                    if v<0:
                        print("CANDIDATE", "I",(0,*range(p,p+r-1)),"J",(0,*range(q,q+r-1)),
                              "(x,a,b) exponents",(r,u,d-u),"coefficient",v,flush=True)
                        return
                    if v and (least is None or v<least[0]):
                        least=(v,p,q,u,d-u)
                    raw=base[u]
                    if (raw-v)*strong[1]>strong[0]*raw:
                        g=gcd(raw,v)
                        strong=((raw-v)//g,raw//g,(r,p,q,u,d-u))
            if r>=15:
                print("completed (r,s)",(r,s),"elapsed",round(monotonic()-start,1),flush=True)
        for j in range(3): grand[j]+=counts[j]
        print("r",r,"principal/unequal",(principal,unequal),"neg/zero/pos",counts,
              "min(value,p,q,u,v)",least,"cumulative",grand,"elapsed",round(monotonic()-start,1),
              flush=True)
        num,den,idx=strong
        print("max correction/raw", (num,den) if den.bit_length()<500 else
              ("floor times 10^9",10**9*num//den),"at",idx,flush=True)
        if monotonic()-start>235:
            break

with tempfile.TemporaryDirectory() as td:
    so=str(Path(td)/"layers.so")
    subprocess.run(["c++","-x","c++","-std=c++17","-O3","-shared","-fPIC","-o",so,"-"],
                   input=src,text=True,check=True)
    lib=ct.CDLL(so)
    lib.layer.argtypes=[ct.c_int]*3+[ct.c_uint32]*3+[ct.POINTER(ct.c_uint32)]
    lib.layer.restype=ct.c_int
    scan(lib)
```
