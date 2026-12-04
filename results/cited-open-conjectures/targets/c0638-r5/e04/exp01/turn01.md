```python
import ctypes as ct
import math
import os
import shutil
import subprocess
import tempfile
from bisect import bisect_left
from fractions import Fraction
from itertools import count, permutations
from pathlib import Path
from sympy import isprime

src = r"""
#include <stdint.h>
#include <string.h>
typedef uint32_t U;
typedef uint64_t V;
enum { T=4096, W=71, D=1444+W-1 };
static U p, neginv, one, wf[T], wi[T], scale[T+1], mono[T];
static U a[T], b[T], c[T], x[T], y[T], g[T], rows[3][D+1];
static U num[D+1], fac[D+1];

static inline U add(U s,U t){ U v=s+t; return v>=p?v-p:v; }
static inline U sub(U s,U t){ return s>=t?s-t:s+p-t; }
static inline U mul(U s,U t){
    V v=(V)s*t;
    U m=(U)v*neginv;
    U q=(U)((v+(V)m*p)>>32);
    return q>=p?q-p:q;
}
static U power(U v,U e){
    U r=one;
    while(e){ if(e&1) r=mul(r,v); v=mul(v,v); e>>=1; }
    return r;
}
static void forward(U *v,int n){
    for(int h=n/2;h;h/=2)
        for(int i=0;i<n;i+=2*h)
            for(int j=0;j<h;j++){
                U s=v[i+j], t=v[i+j+h];
                v[i+j]=add(s,t); v[i+j+h]=mul(sub(s,t),wf[h+j]);
            }
}
static void inverse(U *v,int n){
    for(int h=1;h<n;h*=2)
        for(int i=0;i<n;i+=2*h)
            for(int j=0;j<h;j++){
                U s=v[i+j], t=mul(v[i+j+h],wi[h+j]);
                v[i+j]=add(s,t); v[i+j+h]=sub(s,t);
            }
    for(int i=0;i<n;i++) v[i]=mul(v[i],scale[n]);
}
static void pad(U *dst,const U *v,int used,int n){
    memcpy(dst,v,used*sizeof(U));
    memset(dst+used,0,(n-used)*sizeof(U));
}
/* Unit-series inverse. Cyclic wraparound cannot affect the high half
   of f[0:2h]*g[0:h], which is all the Newton correction needs. */
static void reciprocal(const U *f,int len){
    g[0]=one;
    for(int i=1;i<32;i++){
        U s=0;
        for(int j=1;j<=i;j++) s=add(s,mul(f[j],g[i-j]));
        g[i]=sub(0,s);
    }
    for(int h=32;h<len;h*=2){
        int n=2*h;
        pad(x,f,n<len?n:len,n); pad(y,g,h,n);
        forward(x,n); forward(y,n);
        for(int i=0;i<n;i++) x[i]=mul(x[i],y[i]);
        inverse(x,n);
        memcpy(x,x+h,h*sizeof(U)); memset(x+h,0,h*sizeof(U));
        forward(x,n);
        for(int i=0;i<n;i++) x[i]=mul(x[i],y[i]);
        inverse(x,n);
        for(int i=0;i<h;i++) g[h+i]=sub(0,x[i]);
    }
}
void compute(U prime,U root,U ni,U *out){
    p=prime; neginv=ni; one=((V)1<<32)%p;
    root=(V)root*one%p;
    for(int h=1;h<T;h*=2){
        U w=power(root,T/(2*h)), v=power(w,p-2);
        wf[h]=wi[h]=one;
        for(int j=1;j<h;j++){
            wf[h+j]=mul(wf[h+j-1],w); wi[h+j]=mul(wi[h+j-1],v);
        }
        scale[2*h]=power((V)(2*h)*one%p,p-2);
    }
    memset(mono,0,sizeof(mono)); mono[1]=one; forward(mono,T);
    num[0]=0; fac[0]=one;
    for(int i=1;i<=D;i++){ num[i]=add(num[i-1],one); fac[i]=mul(fac[i-1],num[i]); }
    U *prev=rows[0],*cur=rows[1],*next=rows[2];
    memset(prev,0,sizeof(rows[0])); prev[0]=one;
    U f=power(fac[D],p-2);
    for(int i=D;i>=0;i--){ cur[i]=mul(f,f); f=mul(f,num[i]); }
    const int sizes[]={1369,1444,8};
    for(int j=1;j<=W;j++){
        for(int r=0;r<3;r++){
            int n=sizes[r];
            out[72*r+j]=mul(mul(cur[n],mul(fac[n],fac[n])),1);
        }
        if(j==W) break;
        int len=D-j+1;
        pad(a,cur,len,T);
        for(int i=0;i<len;i++){
            c[i]=mul(num[i+1],cur[i+1]); b[i]=mul(num[i+1],c[i]);
        }
        memset(b+len,0,(T-len)*sizeof(U)); memset(c+len,0,(T-len)*sizeof(U));
        forward(a,T); forward(b,T); forward(c,T);
        /* F_{j+1} F_{j-1} = F_j (z F'_j)' - z (F'_j)^2. */
        for(int i=0;i<T;i++) a[i]=sub(mul(a[i],b[i]),mul(mono[i],mul(c[i],c[i])));
        inverse(a,T);
        if(j>1){
            reciprocal(prev,len);
            memset(a+len,0,(T-len)*sizeof(U)); pad(b,g,len,T);
            forward(a,T); forward(b,T);
            for(int i=0;i<T;i++) a[i]=mul(a[i],b[i]);
            inverse(a,T);
        }
        memcpy(next,a,len*sizeof(U));
        U *tmp=prev; prev=cur; cur=next; next=tmp;
    }
}
"""

ms = (37, 38)
bands = {m*m: (2*m-2*(math.isqrt(m-1)+1), 2*m-math.isqrt(m)) for m in ms}
keys = [(n,j) for n,(lo,hi) in bands.items() for j in range(lo-2,hi+2)]
S = dict.fromkeys(keys, 0)
fac = {n:math.factorial(n) for n in bands}
cat = {n:math.comb(2*n,n)//(n+1) for n in bands}
small = [0]*9
for perm in permutations(range(8)):
    tails = []
    for v in perm:
        i = bisect_left(tails,v)
        if i == len(tails): tails.append(v)
        else: tails[i] = v
    small[len(tails)] += 1
for i in range(1,9):
    small[i] += small[i-1]

M = 1
used = 0
with tempfile.TemporaryDirectory() as td:
    cp = Path(td)/"toda.c"
    lib = Path(td)/"toda.so"
    cp.write_text(src)
    cc = shutil.which("cc") or shutil.which("gcc") or shutil.which("clang")
    if not cc:
        raise RuntimeError("No C compiler available for the modular NTT backend")
    subprocess.run([cc,"-std=c99","-O3","-march=native","-shared","-fPIC",
                    os.fspath(cp),"-o",os.fspath(lib)],check=True)
    calc = ct.CDLL(os.fspath(lib)).compute
    U = ct.c_uint32
    calc.argtypes = [U,U,U,ct.POINTER(U)]
    calc.restype = None
    out = (U*(3*72))()
    for t in range(((1<<30)-2)//4096,0,-1):
        p = 4096*t+1
        if not isprime(p): continue
        for base in count(2):
            root = pow(base,t,p)
            if pow(root,2048,p) == p-1: break
        calc(p,root,(-pow(p,-1,1<<32))%(1<<32),out)
        assert all(out[144+j] == small[min(j,8)]%p for j in range(1,72))
        for r,n in enumerate(bands):
            assert out[72*r+1] == 1 and out[72*r+2] == cat[n]%p
        if M > fac[1444]:
            assert all(S[n,j]%p == out[(0 if n==1369 else 72)+j] for n,j in keys)
            print("CRT primes, modulus bits, independent check prime:",used,M.bit_length(),p)
            break
        inv = pow(M%p,-1,p)
        for n,j in keys:
            v = out[(0 if n==1369 else 72)+j]
            S[n,j] += M*((v-S[n,j])*inv%p)
        M *= p
        used += 1
    else:
        raise ArithmeticError("Insufficient CRT modulus")

def curvature(left,mid,right):
    return Fraction(mid*mid,left*right)
def floor15(r):
    return (10**15*r.numerator)//r.denominator

results = []
print("n k floor(10^15 * [h_k, R_k(S), R_k(h), R_k(P)]) sign(actual gap)")
for n,(lo,hi) in bands.items():
    assert all(0 < S[n,j] <= fac[n] for j in range(lo-2,hi+2))
    masses = {j:S[n,j]-S[n,j-1] for j in range(lo-1,hi+2)}
    assert min(masses.values()) > 0
    h = {j:Fraction(v,S[n,j]) for j,v in masses.items()}
    for j in range(lo-1,hi+1):
        if (2*h[j]-1)*(2*h[j+1]-1) <= 0:
            print("HALF BRACKET",n,j,j+1,"floors",floor15(h[j]),floor15(h[j+1]))
    for k in range(lo,hi+1):
        triple = tuple(masses[j] for j in (k-1,k,k+1))
        rp = curvature(*triple)
        rs = curvature(*(S[n,j] for j in (k-1,k,k+1)))
        rh = curvature(*(h[j] for j in (k-1,k,k+1)))
        assert rp == rs*rh
        results.append((rp,n,k,triple,rh,rs))
        print(n,k,*map(floor15,(h[k],rs,rh,rp)),(rp>1)-(rp<1))
rp,n,k,triple,rh,rs = min(results)
print("CENTERS",len(results),"R(h)<1",sum(r[4]<1 for r in results),
      "R(P)<1",sum(r[0]<1 for r in results),"R(P)=1",sum(r[0]==1 for r in results))
print("MINIMUM",n,k,"ratio floor at 10^20",10**20*rp.numerator//rp.denominator)
for j,v in zip((k-1,k,k+1),triple):
    print("P",n,j,v)
```
