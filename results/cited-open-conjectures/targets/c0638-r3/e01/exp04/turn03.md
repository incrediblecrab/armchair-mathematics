```python
import ctypes as ct
import hashlib
import pathlib
import subprocess
import sys
import tempfile
import time
from decimal import Decimal, localcontext
from math import factorial
from sympy import prevprime

# Jump directly to a target pair of Toda indices instead of propagating
# polynomials through 128 determinants. Write beta_a=t^a U(z),
# beta_{a+1}=t^(a+1) V(z), z=t^2. The Schur flow and (3.2) give
# U'=-(1-z^a U^2)V,  (z*d/dz+a+1)V=(1-z^(a+1)V^2)U.
# The flow beta'_a=(1-beta_a^2)(beta_{a-1}-beta_{a+1}) follows
# inductively from (3.2), starting with beta_0=1, beta_1=I1/I0.
# For H=z*(1-F'_a/F_a), radial Toda (2.47) gives H'=z^a U^2.
# Then zF'_a=(z-H)F_a and (2.7) recovers the fixed-size count.
src = r"""
#include <cstdint>
#include <vector>
using u=uint32_t;
using w=uint64_t;
using vec=std::vector<u>;

static inline w dot(const u *a,const u *b,int len){
    w s=0;
    for(int i=0;i<len;++i) s+=w(a[i])*b[i];
    return s;
}
static inline u sub(u a,u b,u p){return a>=b ? a-b : a+p-b;}
static inline u mul(u a,u b,u p){return w(a)*b%p;}

static u square_coeff(const vec &v,const vec &rev,int n,int d,u p){
    w s=2*dot(v.data(),rev.data()+n-d,(d+1)/2);
    if(!(d%2)) s+=w(v[d/2])*v[d/2];
    return s%p;
}

static u extract(const vec &sq,int a,int n,u p,const vec &inv,u scale){
    vec h(n+1),frev(n+1);
    u f=1;
    frev[n]=1;
    for(int d=1;d<=n;++d){
        int s=d-a-1;
        u convolution=0;
        if(s>=0){
            h[s]=mul(sq[s],inv[d],p);
            convolution=dot(h.data(),frev.data()+n-s,s+1)%p;
        }
        f=mul(sub(f,convolution,p),inv[d],p);
        frev[n-d]=f;
    }
    return mul(f,scale,p);
}

extern "C" void run(int n,int k,u p,u *out){
    vec inv(n+k+3);
    inv[1]=1;
    for(u i=2;i<inv.size();++i) inv[i]=p-mul(p/i,inv[p%i],p);
    u nf=1;
    for(int i=2;i<=n;++i) nf=mul(nf,i,p);
    u scale=mul(nf,nf,p);
    for(int off=0;off<=2;off+=2){
        int a=k-2+off;
        vec U(n+1),V(n+1),ur(n+1),vr(n+1),A(n+1),B(n+1);
        U[0]=1;
        for(int i=1;i<=a;++i) U[0]=mul(U[0],inv[i],p);
        V[0]=mul(U[0],inv[a+1],p);
        for(int d=0;d<=n-a-1;++d){
            if(d){
                int s=d-a-1;
                u x=0,y=0;
                if(s>=0){
                    x=dot(A.data(),vr.data()+n-s,s+1)%p;
                    y=dot(B.data(),ur.data()+n-s,s+1)%p;
                }
                U[d]=mul(sub(x,V[d-1],p),inv[d],p);
                V[d]=mul(sub(U[d],y,p),inv[d+a+1],p);
            }
            ur[n-d]=U[d]; vr[n-d]=V[d];
            A[d]=square_coeff(U,ur,n,d,p);
            B[d]=square_coeff(V,vr,n,d,p);
        }
        out[off]=extract(A,a,n,p,inv,scale);
        out[off+1]=extract(B,a+1,n,p,inv,scale);
    }
}
"""

sys.set_int_max_str_digits(50000)
with tempfile.TemporaryDirectory() as td:
    path = pathlib.Path(td)
    (path/"edge.cc").write_text(src)
    subprocess.run(["c++", "-O3", "-march=native", "-std=c++11", "-shared",
                    "-fPIC", str(path/"edge.cc"), "-o", str(path/"edge.so")], check=True)
    run = ct.CDLL(str(path/"edge.so")).run
    run.argtypes = [ct.c_int, ct.c_int, ct.c_uint32, ct.POINTER(ct.c_uint32)]
    run.restype = None

    for m in (2, 3, 4):
        n, k = m**6, 2*m**3
        nf = factorial(n)
        p, M, X = 1 << 25, 1, [0]*4
        out = (ct.c_uint32*4)()
        start = time.monotonic()
        steps = 0
        while M <= nf:
            p = int(prevprime(p))
            assert p > n+k+3 and (n+1)*(p-1)**2 < 2**64
            run(n, k, p, out)
            u = pow(M, -1, p)
            X = [x + M*((u*(r-x%p))%p) for x, r in zip(X, out)]
            M *= p
            steps += 1
            if m == 4 and steps == 12:
                print("m=4 projected seconds:",
                      round((time.monotonic()-start)*nf.bit_length()/M.bit_length()), flush=True)
        assert 0 < X[0] < X[1] < X[2] < X[3] <= nf
        a,b,c = [y-x for x,y in zip(X,X[1:])]
        D = b*b-a*c
        text = str(D)
        digest = hashlib.sha256(text.encode()).hexdigest()
        if m in (2,3):
            assert digest == {2:"91c5c707f546e0f2c8b5613420f0d9b8d87771ed2507df5362b93688a9c0ff4f",
                              3:"012ddd5a134096d8b357f68b6e638f13de047ae3c2e4dec05011dfb480ed6705"}[m]
        print("m,n,k =", m,n,k, "CRT primes =", steps, "sign(D) =", (D>0)-(D<0))
        print("floor(10^15 D/(a*c)) =", (10**15*D)//(a*c))
        print("D: digits, first 32, last 32, SHA256(decimal) =",
              len(str(abs(D))), text[:32], text[-32:], digest)
        with localcontext() as ctx:
            ctx.prec = 30
            print("m^2 C =", m*m*(Decimal(b*b)/Decimal(a*c)).ln(), flush=True)
        if D < 0:
            print("exact left, middle, right, D:", a,b,c,D)
            break
```
