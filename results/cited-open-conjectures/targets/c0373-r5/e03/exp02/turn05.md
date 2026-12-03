```python
import ctypes as C
import ctypes.util
import math
import os
import subprocess
import sys
import tempfile
import time
import numpy as np
from sympy import nextprime, prevprime

# Test both sites suggested by the refined profile scan: s=16 for the
# absolute discriminator, and the lattice sites near s=0 for relative competition.
src = r'''
#include <algorithm>
#include <vector>
using U=unsigned long;
using V=std::vector<U>;
extern "C" U __gmpn_mul(U*,const U*,long,const U*,long);
extern "C" void __gmpn_sqr(U*,const U*,long);
struct Count {
    int n,k,N; U p,seed;
    V c,w,f,S,T,H,tmp,iv;
    Count(int n,int k,U p):n(n),k(k),N(1),p(p) {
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
    void send(const V& x,const V& ker,V& out,int l,int b,int mult) {
        int off=k+1,d=2*b-off;
        if(d<=0) return;
        if(b>=d) __gmpn_mul(tmp.data(),x.data()+l,b,ker.data()+off,d);
        else __gmpn_mul(tmp.data(),ker.data()+off,d,x.data()+l,b);
        for(int i=std::max(b,off);i<2*b;++i) out[l+i]+=mult*tmp[i-off];
    }
    void solve(int l,int len,bool linear) {
        if(len<=k+1) {
            for(int i=l;i<l+len;++i)
                if(linear) f[i]=i?(f[i-1]+p-H[i]%p)*iv[i]%p:1;
                else coeff(i);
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
extern "C" U countmod(int n,int k,U p) { return Count(n,k,p).run(); }
'''

gmpname = ctypes.util.find_library("gmp")
gmp = C.CDLL(gmpname)
mul, sqr = gmp.__gmpn_mul, gmp.__gmpn_sqr
mul.argtypes = [C.c_void_p,C.c_void_p,C.c_long,C.c_void_p,C.c_long]
mul.restype = C.c_ulong
sqr.argtypes = [C.c_void_p,C.c_void_p,C.c_long]
sqr.restype = None
assert C.c_int.in_dll(gmp,"__gmp_bits_per_limb").value == 64
assert sys.byteorder == "little" and C.sizeof(C.c_ulong) == 8

def product(a,b):
    if min(a.bit_length(),b.bit_length()) < 12000:
        return a*b
    if a.bit_length()<b.bit_length():
        a,b=b,a
    na,nb=(a.bit_length()+63)//64,(b.bit_length()+63)//64
    aa=a.to_bytes(8*na,"little")
    z=C.create_string_buffer(8*(na+nb))
    if a is b:
        sqr(z,aa,na)
    else:
        mul(z,aa,na,b.to_bytes(8*nb,"little"),nb)
    return int.from_bytes(z.raw,"little")

def toda(n,K,p0):
    # Independent residue from the Bessel determinants, at a prime NOT in the CRT.
    d=n+K-1
    assert 2*(d+1)*p0*p0 < 2**64
    p=np.uint64(p0)
    off=np.uint64((d+1)*p0*p0)
    I=np.arange(d+1,dtype=np.uint64)
    def conv(a,b,l):
        a,b=a[:l],b[:l]
        if len(a)<len(b): a,b=b,a
        z=np.empty(len(a)+len(b),dtype=np.uint64)
        mul(z.ctypes.data,a.ctypes.data,len(a),b.ctypes.data,len(b))
        return z[:l]
    def inv(a,l):
        b=np.ones(1,dtype=np.uint64)
        while len(b)<l:
            h=len(b); t=min(2*h,l)
            e=conv(a,b,t)[h:t]%p
            b=np.concatenate((b,(p-conv(b,e,t-h)%p)%p))
        return b
    h=pow(math.factorial(d)%p0,-1,p0)
    f=np.empty(d+1,dtype=np.uint64)
    for i in range(d,-1,-1):
        f[i]=h*h%p0
        h=h*i%p0
    scale=pow(math.factorial(n)%p0,2,p0)
    counts={}
    for k in range(1,K+1):
        counts[k]=int(f[n])*scale%p0
        if k==K: break
        idx=I[:len(f)]
        tf=idx*f%p
        y=(conv(f,idx*tf%p,len(f))[1:]+off-conv(tf,tf,len(f))[1:])%p
        g=y if k==1 else conv(y,oldinv,len(y))%p
        if k+1<K: oldinv=inv(f,len(g)-1)
        f=g
    return counts

def scan(m,kl,kr,d,u):
    n=m**6
    base={k:u[k]-u[k-1] for k in range(kl-d,kr+d+1)}
    assert min(base.values())>0
    a=base
    prev={}
    for ell in range(1,d+1):
        b,cur={},{}
        for k in range(min(a)+1,max(a)):
            vv=product(a[k],a[k])
            z=vv-product(a[k-1],a[k+1])
            if z<=0:
                sys.set_int_max_str_digits(0)
                print("NONPOSITIVE",n,k,ell,"sign",(z>0)-(z<0),
                      "exact base stencil",[base[i] for i in range(k-ell,k+ell+1)],flush=True)
                raise SystemExit
            b[k]=z
            if kl<=k<=kr: cur[k]=(z,vv)
        margins=[10**9*z//vv for z,vv in cur.values()]
        ratios=[]
        if prev:
            # rho=(m_-*m_+/m_center^2-1)/(R_center^2-1)
            #    =1-m_next/(2*m_center-m_center^2). Failure is rho>1.
            for k,(zn,vn) in cur.items():
                z,v=prev[k]
                num=product(zn,product(v,v))
                den=product(vn,product(z,2*v-z))
                ratios.append(10**9*(den-num)//den)
        print("m,k-range,depth,margin floors,relative competition floors:",
              m,(kl,kr),ell,margins,ratios,flush=True)
        a,prev=b,cur

start=time.monotonic()
with tempfile.TemporaryDirectory() as td:
    so=os.path.join(td,"count.so")
    subprocess.run(["g++","-std=c++17","-O3","-shared","-fPIC","-x","c++","-",
                    "-o",so,"-l:"+gmpname],input=src,text=True,check=True)
    lib=C.CDLL(so)
    calc=lib.countmod
    calc.argtypes=[C.c_int,C.c_int,C.c_ulong]
    calc.restype=C.c_ulong
    for m in (3,4):
        n=m**6
        center=2*m**3
        windows=[(center,center+math.ceil(0.75*m)),(center+16*m,center+16*m)]
        d=7
        keys=sorted({k for l,r in windows for k in range(l-d-1,r+d+1)})
        fact=math.factorial(n)
        M,p,ps=1,2**25,[]
        while M<=fact:
            p=int(nextprime(p)); M*=p; ps.append(p)
        assert 2*((1<<(n-1).bit_length())+1)*p*p < 2**64
        ws=[(M//p)*pow(M//p,-1,p) for p in ps]
        checkprime=int(prevprime(2**25))
        check=toda(n,max(keys),checkprime)
        vals={}
        for k in keys:
            v=sum(w*calc(n,k,p) for p,w in zip(ps,ws))%M
            assert 0<v<=fact and v%checkprime==check[k], (n,k)
            vals[k]=v
        print("Verified bounded counts: n, number, CRT primes, independent Toda prime, seconds:",
              n,len(vals),len(ps),checkprime,round(time.monotonic()-start,1),flush=True)
        for l,r in windows:
            scan(m,l,r,d,vals)
```
