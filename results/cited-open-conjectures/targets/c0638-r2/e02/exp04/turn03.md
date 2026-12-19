```python
import ctypes
import os
import shutil
import subprocess
import sys
import tempfile
from decimal import Decimal, localcontext
from math import factorial
from time import monotonic
from sympy import isprime

# Accelerate radial Toda by eliminating the neighboring indices. With
# z=t^2, h=z-zF'_j/F_j, b=beta_j and v=beta_{j-1}, (2.47) gives h'=b^2.
# Differentiating the Szego ratio using L'_j=2 sum_i beta_i beta_{i-1}
# and then applying (3.2) gives t db/dt=2t(1-b^2)v-jb.
# The finite-boundary identity preceding (2.54) gives
# h-zh'=t^2(1-b^2)v^2-jtbv. Eliminating v and differentiating yields
# z^2 h''' + z h'' - j^2 h' - 2h + 4zh' + 4h'h - 6z(h')^2 = 0.
# The first nonzero coefficient is h[j+1]=(j+1)/((j+1)!)^2, since only
# the identity permutation has LIS j+1 at size j+1. Recover F by zF'=(z-h)F.
src = r'''
#include <algorithm>
#include <cstdint>
#include <vector>
using u=uint32_t;
using w=uint64_t;
using V=std::vector<u>;
using W=std::vector<w>;
static u power(u x,u e,u p){
    u a=1;
    while(e){if(e&1)a=w(a)*x%p; x=w(x)*x%p;e>>=1;} return a;
}
struct Transform{
    int L;u p,invL; V rev,roots[2],quot[2];
    Transform(int l,u mod):L(l),p(mod),invL(power(l,p-2,p)),rev(l){
        u root=0;
        for(u g=2;;++g){root=power(g,(p-1)/L,p);if(power(root,L/2,p)!=1)break;}
        for(int i=1;i<L;++i)rev[i]=(rev[i/2]>>1)|((i&1)*(L/2));
        for(int d=0;d<2;++d){
            roots[d].resize(L);quot[d].resize(L);
            for(int s=1;s<L;s*=2){
                u a=1,b=power(root,L/(2*s),p);
                for(int r=0;r<s;++r){
                    roots[d][s+r]=a;quot[d][s+r]=(w(a)<<32)/p;a=w(a)*b%p;
                }
            }
            root=power(root,p-2,p);
        }
    }
    void apply(V &v,int d)const{
        for(int i=0;i<L;++i)if(i<int(rev[i]))std::swap(v[i],v[rev[i]]);
        for(int s=1;s<L;s*=2)for(int a=0;a<L;a+=2*s)for(int r=0;r<s;++r){
            u x=v[a+r],y=v[a+s+r];
            u hi=w(y)*quot[d][s+r]>>32;
            u z=y*roots[d][s+r]-hi*p;if(z>=p)z-=p;
            u sum=x+z,dif=x+p-z;
            v[a+r]=sum>=p?sum-p:sum;v[a+s+r]=dif>=p?dif-p:dif;
        }
        if(d)for(auto &x:v)x=w(x)*invL%p;
    }
    void unpack(const W &acc,V &carry,V &out)const{
        V tmp(L);int B=L/2;
        for(int i=0;i<L;++i)tmp[i]=acc[i]%p;
        apply(tmp,1);
        for(int i=0;i<B;++i){
            u x=tmp[i]+carry[i];out[i]=x>=p?x-p:x;carry[i]=tmp[B+i];
        }
    }
};
extern "C" u coeff(int n,int j,int B,u p){
    int L=2*B,T=n/B;
    Transform fft(L,p);
    V inv(n+j+2);inv[1]=1;
    for(int q=2;q<int(inv.size());++q)inv[q]=p-w(p/q)*inv[p%q]%p;
    u seed=1;
    for(int q=1;q<=j+1;++q)seed=w(seed)*inv[q]%p;
    seed=w(seed)*seed%p*(j+1)%p;
    std::vector<V> H(T+1,V(L)),D(T+1,V(L)),F(T+1,V(L));
    V cH(B),cD(B),cF(B),sH(B),sD(B),sF(B);
    u lastH=0,lastF=0;
    for(int t=0;t<=T;++t){
        W ah(L),ad(L),af(L);
        for(int b=1;b<t;++b)for(int i=0;i<L;++i){
            ah[i]+=w(H[b][i])*H[t-b][i];
            ad[i]+=w(D[b][i])*D[t-b][i];
        }
        fft.unpack(ah,cH,sH);fft.unpack(ad,cD,sD);
        for(int i=0;i<B && t*B+i<=n;++i){
            int q=t*B+i;u x=0;
            if(q==j+1)x=seed;
            if(q>j+1){
                u pos=6*w(sD[i])%p;
                u neg=(2*w(q)*sH[i]+(4*w(q)-6)*lastH)%p;
                u div=w(inv[q])*inv[q-1-j]%p*inv[q-1+j]%p;
                x=w(pos+p-neg)*div%p;
            }
            H[t][i]=lastH=x;D[t][i]=w(q)*x%p;
        }
        fft.apply(H[t],0);fft.apply(D[t],0);
        // H[0] is identically zero because B <= j+1.
        for(int b=1;b<=t;++b)for(int i=0;i<L;++i)
            af[i]+=w(H[b][i])*F[t-b][i];
        fft.unpack(af,cF,sF);
        for(int i=0;i<B && t*B+i<=n;++i){
            int q=t*B+i;
            F[t][i]=lastF=q?w(lastF+p-sF[i])*inv[q]%p:1;
        }
        if(t!=T)fft.apply(F[t],0);
    }
    return lastF;
}
'''
sys.set_int_max_str_digits(0)
start = monotonic()
with tempfile.TemporaryDirectory() as tmp:
    cc = shutil.which("c++") or shutil.which("g++")
    assert cc, "C++ compiler unavailable"
    so = os.path.join(tmp, "coeff.so")
    subprocess.run([cc, "-O3", "-std=c++17", "-shared", "-fPIC", "-x", "c++",
                    "-", "-o", so], input=src, text=True, check=True)
    lib = ctypes.CDLL(so)
    coeff = lib.coeff
    coeff.argtypes = [ctypes.c_int]*3 + [ctypes.c_uint32]
    coeff.restype = ctypes.c_uint32

    for m,k,B,expected in [(2,11,8,2134053343948471),
                           (3,46,32,1267946238221873),
                           (4,118,64,None)]:
        n = m**6
        bound = factorial(n)
        L = 2*B
        p = 2**27+1
        Q, count, P = 1, 0, [0]*3
        while True:
            while not isprime(p):
                p += L
            assert p > n+k and (n//B)*(p-1)**2 < 2**64 and B<=k-1
            F = [coeff(n,j,B,p) for j in range(k-2,k+2)]
            scale = (bound % p)**2 % p
            a = [(y-x)*scale % p for x,y in zip(F,F[1:])]
            if Q > bound:
                assert a == [x%p for x in P]
                break
            invQ = pow(Q,-1,p)
            P = [x+Q*((y-x)*invQ%p) for x,y in zip(P,a)]
            Q *= p
            count += 1
            p += L
        assert min(P)>0 and sum(P)<=bound
        l,c,r = P
        num,den = c*c,l*r
        scaled_ratio = 10**15*num//den
        if expected is not None:
            assert scaled_ratio == expected
        print("m,n,k",m,n,k,"primes",count,"bits Q,n!",Q.bit_length(),bound.bit_length(),
              "extra prime",p,"minor sign",(num>den)-(num<den),
              "floor(10^15 R)",scaled_ratio,flush=True)
        with localcontext() as ctx:
            ctx.prec = 32
            print("m^2 log R",m*m*(Decimal(num)/Decimal(den)).ln(),
                  "elapsed",round(monotonic()-start,2),flush=True)
        if num<=den:
            print("P triple",P,"minor",num-den,flush=True)
```
