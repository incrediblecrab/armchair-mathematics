```python
import ctypes as ct
import subprocess
import tempfile
import time
from pathlib import Path
from math import factorial, comb
from decimal import Decimal, localcontext
from sympy import prevprime

# Evaluate Toda modulo distinct primes. Pack polynomial coefficients in
# base 2^64: degree < 2048 and p < 2^26 ensure products have no carries.
src = r"""
#include <stdint.h>
#include <string.h>
typedef unsigned long W;
_Static_assert(sizeof(W)==8, "64-bit GMP limbs required");
extern void __gmpn_sqr(W*,const W*,long);
extern W __gmpn_mul(W*,const W*,long,const W*,long);
static W p,recip;
static inline W red(W x) {
    W q=(W)(((unsigned __int128)x*recip)>>64), r=x-q*p;
    return r>=p?r-p:r;
}
static inline W sub(W x,W y) { return x>=y?x-y:x+p-y; }

/* Solve f*c=rhs in place, f[0]=1. Contributions from indices
   below lo have already been subtracted on entry. */
static void solve(W *c,const W *f,int lo,int hi,W *tmp) {
    int len=hi-lo;
    if(len<=32) {
        for(int j=lo;j<hi;j++) {
            W s=0;
            for(int i=lo;i<j;i++) s+=c[i]*f[j-i];
            c[j]=sub(c[j],red(s));
        }
    } else {
        int mid=lo+len/2;
        solve(c,f,lo,mid,tmp);
        __gmpn_mul(tmp,f,len,c+lo,mid-lo);
        for(int j=mid;j<hi;j++) c[j]=sub(c[j],red(tmp[j-lo]));
        solve(c,f,mid,hi,tmp);
    }
}
void rows(unsigned prime,int N,int A,int nr,const int *ns,unsigned *out) {
    p=prime; recip=~(W)0/p;
    W buf[3][N+1], der[N+1], square[2*N+2], tmp[2*N+2];
    W inv[N+1], fs[nr];
    W *old=buf[0],*cur=buf[1],*next=buf[2];
    memset(old,0,(N+1)*sizeof(W)); old[0]=cur[0]=inv[1]=1;
    W fac=1;
    for(int i=1;i<=N;i++) {
        if(i>1) inv[i]=p-red((p/i)*inv[p%i]);
        cur[i]=red(red(cur[i-1]*inv[i])*inv[i]);
        fac=red(fac*i);
        for(int t=0;t<nr;t++) if(ns[t]==i) fs[t]=red(fac*fac);
    }
    for(int a=1,L=N;a<=A;a++,L--) {
        for(int t=0;t<nr;t++)
            out[t*(A+1)+a]=red(sub(cur[ns[t]],old[ns[t]])*fs[t]);
        if(a==A) break;
        for(int i=0;i<=L;i++) der[i]=red(i*cur[i]);
        __gmpn_sqr(square,cur,L+1);
        __gmpn_sqr(tmp,der,L+1);
        /* [z^(j-1)] numerator =
           (j^2/2)[z^j]F^2 - 2[z^j](zF')^2. */
        for(int j=1;j<=L;j++) {
            W h=red(red(square[j])*j*j);
            h=(h+(h&1)*p)/2;
            next[j-1]=sub(h,red(2*red(tmp[j])));
        }
        solve(next,old,0,L,tmp);
        W *swap=old; old=cur; cur=next; next=swap;
    }
}
"""

def summarize(m, prefix):
    n, k = m*m, 3*m
    assert prefix[1] == 1 and prefix[2] == comb(2*n,n)//(n+1)-1
    assert min(prefix[1:]) > 0 and sum(prefix) <= factorial(n)

    # Exact Charlier U's and rigorous two-row overcount bounds.
    fac = [1]
    for i in range(1,n+1):
        fac.append(i*fac[-1])
    c = [1,n-1]
    for j in range(2,n):
        c.append((n-j)*c[-1]-(j-1)*c[-2])
    d = [x*x for x in c]
    hi = [0]*(n+1)
    u = 0
    for r in range(n):
        inc, rem = divmod(d[0],fac[r])
        assert rem == 0
        u += inc
        hi[n-r] = u
        d = [y-x for x,y in zip(d,d[1:])]
    lo = hi.copy()
    for a in range(1,n+1):
        s, h = n-2*a-2, (a+2)**2
        if s >= 0:
            lo[a] = (max(0, hi[a] - fac[n]**2*h**2 //
                         (fac[a+1]**4*fac[s]*(h-s)**2)) if s<h else 0)
        if a < len(prefix):
            assert lo[a] <= prefix[a] <= hi[a]
            lo[a] = hi[a] = prefix[a]

    best = n-1
    def ratio(a):
        return hi[a]**2, hi[a-1]*hi[a+1]
    bn,bd = ratio(best)
    for a in range(2,n):
        if all(lo[j]==hi[j] for j in (a-1,a,a+1)):
            x,y = ratio(a)
            if x*bd < bn*y:
                best,bn,bd = a,x,y
    unresolved = [a for a in range(2,n) if a != best and
                  lo[a]**2*bd <= bn*hi[a-1]*hi[a+1]]
    x,y = ratio(k)
    D = x-y
    print("m,n,k =",m,n,k,
          "D sign, |D| bit length, D mod 10^18 =",
          (D>0)-(D<0),abs(D).bit_length(),D%10**18,
          "floor(10^18 R) =",10**18*x//y, flush=True)
    with localcontext() as ctx:
        ctx.prec = 32
        print("m*C =",m*(Decimal(x)/Decimal(y)).ln(),
              "versus",2/Decimal(5).sqrt(), flush=True)
    print("best exact center, floor(10^18 R_best), unresolved competitors =",
          best,10**18*bn//bd,unresolved, flush=True)
    if D < 0:
        print("counterexample counts in increasing width order:",
              prefix[k-1:k+2], flush=True)

ms = list(range(32,37))
ns = [4]+[m*m for m in ms]
A = 3*max(ms)+1
N = max(ns)+A+2
assert N+1 < 2048
start = time.monotonic()
with tempfile.TemporaryDirectory() as td:
    cp = Path(td)/"toda.c"
    so = Path(td)/"toda.so"
    cp.write_text(src)
    subprocess.run(["cc","-O3","-march=native","-shared","-fPIC",
                    str(cp),"-l:libgmp.so.10","-o",str(so)],check=True)
    lib = ct.CDLL(str(so))
    run = lib.rows
    run.argtypes = [ct.c_uint,ct.c_int,ct.c_int,ct.c_int,
                    ct.POINTER(ct.c_int),ct.POINTER(ct.c_uint)]
    run.restype = None
    degrees = (ct.c_int*len(ns))(*ns)
    out = (ct.c_uint*((A+1)*len(ns)))()
    counts = {m:[0]*(A+1) for m in ms}
    limits = {m:factorial(m*m) for m in ms}
    p,M,num = 2**26,1,0
    while counts:
        p = int(prevprime(p))
        run(p,N,A,len(ns),degrees,out)
        assert list(out[1:5]) == [1,13,9,1] and not any(out[5:A+1])
        invM = pow(M,-1,p)
        for t,m in enumerate(ms,1):
            if m not in counts:
                continue
            row = counts[m]
            base = t*(A+1)
            for a in range(1,A+1):
                row[a] += M*(((out[base+a]-row[a])*invM)%p)
        M *= p
        num += 1
        for m in ms:
            if m in counts and M > limits[m]:
                print("CRT unique for m =",m,"after",num,"primes",flush=True)
                summarize(m,counts.pop(m))
        if time.monotonic()-start > 278:
            print("time limit checkpoint:",num,"primes,",M.bit_length(),
                  "bits, unfinished m:",list(counts),flush=True)
            break
```
