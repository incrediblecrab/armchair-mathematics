```python
import ctypes as C
import ctypes.util
import math
import os
import subprocess
import sys
import tempfile
import time
from sympy import nextprime

# Scan the entire refined profile grid available at m=3, not just its predicted
# maximizers. At m=4 test both ends, including the previously untested left end.
# Record local strong ratios as well: once attained, that site cannot be a
# location of the row's FIRST negative entry at any later depth.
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
gname = ctypes.util.find_library("gmp")
gmp = C.CDLL(gname)
mul, sqr = gmp.__gmpn_mul, gmp.__gmpn_sqr
mul.argtypes = [C.c_void_p,C.c_void_p,C.c_long,C.c_void_p,C.c_long]
mul.restype = C.c_ulong
sqr.argtypes = [C.c_void_p,C.c_void_p,C.c_long]
sqr.restype = None
assert C.c_int.in_dll(gmp,"__gmp_bits_per_limb").value == 64
assert sys.byteorder == "little" and C.sizeof(C.c_ulong) == 8

def prod(a,b):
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

def scan(n,l,r,d,u):
    scale=10**9
    base={k:u[k]-u[k-1] for k in range(l-d,r+d+1)}
    assert min(base.values())>0
    a,old=base,{}
    print("n, k-range:",n,(l,r),flush=True)
    print("depth | min margin floor @ k | max relative competition floor @ k | sites satisfying 3*z >= 2*v^2",flush=True)
    for ell in range(1,d+1):
        b,cur,margin,rel={},{},{},{}
        for k in range(min(a)+1,max(a)):
            v2=prod(a[k],a[k])
            z=v2-prod(a[k-1],a[k+1])
            if z<=0:
                sys.set_int_max_str_digits(0)
                print("NONPOSITIVE",n,k,ell,"sign",(z>0)-(z<0),
                      "exact radius-d base stencil",[base[i] for i in range(k-ell,k+ell+1)],flush=True)
                raise SystemExit
            b[k]=z
            if l<=k<=r:
                cur[k]=z,v2
                margin[k]=scale*z//v2
                if old:
                    t,v=old[k]
                    den=prod(v2,prod(t,2*v-t))
                    num=prod(z,prod(v,v))
                    rel[k]=scale*(den-num)//den
        km=min(margin,key=margin.get)
        kr=max(rel,key=rel.get) if rel else None
        print(ell,(margin[km],km),(rel[kr],kr) if rel else None,
              sum(3*z>=2*v for z,v in cur.values()),flush=True)
        if n==729 and ell==1:
            assert margin[84]==31372736
        if n==4096 and l==192 and ell==7:
            assert margin[192]==590375627
        a,old=b,cur

start=time.monotonic()
with tempfile.TemporaryDirectory() as td:
    so=os.path.join(td,"count.so")
    subprocess.run(["g++","-std=c++17","-O3","-shared","-fPIC","-x","c++","-",
                    "-o",so,"-l:"+gname],input=src,text=True,check=True)
    lib=C.CDLL(so)
    calc=lib.countmod
    calc.argtypes=[C.c_int,C.c_int,C.c_ulong]
    calc.restype=C.c_ulong
    for m,windows in [(3,[(18,102)]),(4,[(192,192),(80,80)])]:
        n,d=m**6,8
        fact=math.factorial(n)
        M,p,ps=1,2**25,[]
        while M<=fact:
            p=int(nextprime(p)); M*=p; ps.append(p)
        assert 2*((1<<(n-1).bit_length())+1)*p*p < 2**64
        ws=[(M//p)*pow(M//p,-1,p) for p in ps]
        for l,r in windows:
            vals={k:sum(w*calc(n,k,p) for p,w in zip(ps,ws))%M
                  for k in range(l-d-1,r+d+1)}
            assert all(0<v<=fact for v in vals.values())
            scan(n,l,r,d,vals)
            print("elapsed seconds",round(time.monotonic()-start,1),flush=True)
```
