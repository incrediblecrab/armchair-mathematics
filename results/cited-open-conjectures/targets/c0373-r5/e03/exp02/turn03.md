```python
import ctypes as C
import ctypes.util
import math
import os
import subprocess
import tempfile
import time
from sympy import nextprime

# For fixed k use the hard-edge sigma form for Gessel's Bessel determinant.
# F(t)=U_k(sqrt(t)), v=t-t*(log F)', theta=t*d/dt.
# (t*v'')^2 + 4*v'*(v-t*v')*(v'-1) - k^2*(v')^2 = 0.
# Differentiate and cancel 2*v'' in formal series. Writing c_r=[t^r]v:
# r*((r-1)^2-k^2)*c_r = (6-4r)c_{r-1}
#                        -2r*[t^r]v^2 + 6*[t^r](theta v)^2.
# The exceptional coefficient c_{k+1}=1/(k!*(k+1)!) follows because
# the decreasing permutation is the first one excluded by LIS <= k.
# Finally theta F=(t-v)F. All computations below are modular integers.
src = r'''
#include <algorithm>
#include <vector>
#include <cstdint>
using U=unsigned long;
using A=std::vector<U>;
extern "C" U __gmpn_mul(U*,const U*,long,const U*,long);
extern "C" void __gmpn_sqr(U*,const U*,long);
struct Calc {
    int n,k,N; U p,seed;
    A c,w,f,S,T,H,tmp,iv;
    Calc(int nn,int kk,U pp):n(nn),k(kk),N(1),p(pp) {
        while(N<n) N*=2;
        for(auto a:{&c,&w,&f,&S,&T,&H}) a->resize(N+1);
        tmp.resize(2*N+2); iv.resize(N+k+2); iv[1]=1;
        for(int i=2;i<(int)iv.size();++i) iv[i]=p-(p/i)*iv[p%i]%p;
        U u=1; for(int i=1;i<=k;i++) u=u*iv[i]%p;
        seed=u*u%p*iv[k+1]%p;
    }
    void coeff(int r) {
        if(r<=k) return;
        if(r==k+1) c[r]=seed;
        else {
            U den=iv[r]*iv[r-1-k]%p*iv[r-1+k]%p;
            U z=(4*p+6-4*r)*c[r-1]+(2*p-2*r)*(S[r]%p)+6*(T[r]%p);
            c[r]=(z%p)*den%p;
        }
        w[r]=r*c[r]%p;
    }
    // Send contributions from the completed left half to the right half.
    // The kernel starts at degree k+1. Packed product has no limb carries.
    void send(const A& x,const A& kernel,A& out,int l,int b,int mult) {
        int off=k+1, d=2*b-off;
        if(d<=0) return;
        if(b>=d) __gmpn_mul(tmp.data(),x.data()+l,b,kernel.data()+off,d);
        else __gmpn_mul(tmp.data(),kernel.data()+off,d,x.data()+l,b);
        for(int i=std::max(b,off);i<2*b;++i) out[l+i]+=mult*tmp[i-off];
    }
    void solve(int l,int len,bool linear) {
        if(len<=k+1) {
            for(int i=l;i<l+len;++i) {
                if(!linear) coeff(i);
                else f[i]=i ? (f[i-1]+p-H[i]%p)*iv[i]%p : 1;
            }
            return;
        }
        int b=len/2;
        solve(l,b,linear);
        if(linear) send(f,c,H,l,b,1);
        else {send(c,c,S,l,b,2);send(w,w,T,l,b,2);}
        solve(l+b,b,linear);
    }
    U run() {
        for(int h=1;h<N;h*=2) {
            if(h>k+1) {
                __gmpn_sqr(tmp.data(),c.data(),h);
                for(int r=h;r<2*h;r++) S[r]=tmp[r];
                __gmpn_sqr(tmp.data(),w.data(),h);
                for(int r=h;r<2*h;r++) T[r]=tmp[r];
            }
            solve(h,h,false);
        }
        solve(0,N,true);
        if(n==N) {
            for(int i=1;i<N;i++) {S[N]+=c[i]*c[N-i];T[N]+=w[i]*w[N-i];}
            coeff(N);
            for(int i=k+1;i<=N;i++) H[N]+=c[i]*f[N-i];
            f[N]=(f[N-1]+p-H[N]%p)*iv[N]%p;
        }
        U fact=1;for(int i=2;i<=n;i++) fact=fact*i%p;
        return f[n]*fact%p*fact%p;
    }
};
extern "C" unsigned long countmod(int n,int k,unsigned long p) {
    return Calc(n,k,p).run();
}
'''
start = time.monotonic()
with tempfile.TemporaryDirectory() as td:
    so = os.path.join(td, "sigma.so")
    subprocess.run(["g++", "-std=c++17", "-O3", "-shared", "-fPIC", "-x", "c++",
                    "-", "-o", so, "-l:" + ctypes.util.find_library("gmp")],
                   input=src, text=True, check=True)
    lib = C.CDLL(so)
    calc = lib.countmod
    calc.argtypes = [C.c_int, C.c_int, C.c_ulong]
    calc.restype = C.c_ulong

    def extractor(n):
        fact = math.factorial(n)
        N = 1 << (n-1).bit_length()
        M, p, ps = 1, 2**25, []
        while M <= fact:
            p = int(nextprime(p))
            M *= p
            ps.append(p)
        assert 2*(N+1)*p*p < 2**64 and C.sizeof(C.c_ulong) == 8
        ws = [(M//p)*pow(M//p,-1,p) for p in ps]
        def bounded(k):
            ans = sum(w*calc(n,k,p) for p,w in zip(ps,ws)) % M
            assert 0 < ans <= fact
            return ans
        print("n, CRT primes, modulus bits:", n, len(ps), M.bit_length(), flush=True)
        return bounded

    b10 = extractor(10)
    u = [0]+[b10(k) for k in range(1,11)]
    assert [b-a for a,b in zip(u,u[1:])] == [1,16795,569794,1604098,1100902,296326,38281,2521,81,1]

    def at(m, k, d, counts):
        a = [counts[i]-counts[i-1] for i in range(k-d,k+d+1)]
        assert min(a)>0
        for ell in range(1,d+1):
            v2 = a[len(a)//2]**2
            a = [v*v-u*w for u,v,w in zip(a,a[1:],a[2:])]
            if min(a)<=0:
                i = min(range(len(a)),key=a.__getitem__)
                print("NONPOSITIVE m,n,k,depth,sign:",m,m**6,k-d+ell+i,ell,
                      (a[i]>0)-(a[i]<0),flush=True)
                raise SystemExit
        return (10**9*a[0])//v2

    # Independent extraction check against the Toda run at the selected site.
    b729 = extractor(729)
    vals = {i:b729(i) for i in range(81,87)}
    assert [at(3,84,d,vals) for d in (1,2)] == [31372736,61316243]
    print("Independent n=729 check agrees at both depths.", flush=True)

    # s=10 maximized the discriminator at every scanned j.
    # Increase the finite scale from m=3 to m=4, without extrapolating signs.
    m,k,n = 4,168,4096
    bounded = extractor(n)
    vals = {}
    t0 = time.monotonic()
    for d in range(1,9):
        missing = [i for i in range(k-d-1,k+d+1) if i not in vals]
        if vals:
            sec = (time.monotonic()-t0)/len(vals)
            if time.monotonic()-start + 1.3*len(missing)*sec > 280:
                break
        for i in missing:
            vals[i] = bounded(i)
        print("m,n,k,depth, floor(10^9*(v^2-uw)/v^2), elapsed:",
              m,n,k,d,at(m,k,d,vals), round(time.monotonic()-start,1), flush=True)
```
