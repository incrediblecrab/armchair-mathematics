```python
import os
import shutil
import subprocess
import sys
import tempfile
from ctypes.util import find_library
from math import comb, factorial
from pathlib import Path
from time import monotonic

sys.set_int_max_str_digits(0)
start = monotonic()
cc = shutil.which("cc") or shutil.which("gcc") or shutil.which("clang")
print("compiler", cc, "GMP", find_library("gmp"), flush=True)

src = r"""
#include <gmp.h>
#include <stdio.h>
#include <stdlib.h>

enum { N=1024, W=N+1 };
static mpz_t H[N+2][W], c[W], d[W], w[W];

static void emit(int m, mpz_srcptr fac) {
    mpz_t f, prev, a;
    mpz_inits(f,prev,a,NULL);
    mpz_set_ui(w[m],1);
    for (int i=m;i>=1;--i) {
        mpz_mul_ui(w[i-1],w[i],(unsigned long)i*i);
        mpz_divexact_ui(w[i-1],w[i-1],m-i+1);
    }
    printf("ROW %d\n",m);
    for (int k=1;k<=m;++k) {
        mpz_set(f,fac);
        for (int i=k+1;i<=m;++i) mpz_addmul(f,w[i],H[k][i]);
        mpz_sub(a,f,prev);
        mpz_out_str(stdout,16,a);
        putchar('\n');
        mpz_swap(f,prev);
    }
    fflush(stdout);
    mpz_clears(f,prev,a,NULL);
}

int main(void) {
    for (int k=0;k<N+2;++k) {
        for (int i=0;i<W;++i) mpz_init(H[k][i]);
        mpz_set_ui(H[k][0],1);
    }
    for (int i=0;i<W;++i) mpz_inits(c[i],d[i],w[i],NULL);
    mpz_t fac, b, last, t, p;
    mpz_inits(fac,b,last,t,p,NULL);
    mpz_set_ui(fac,1);
    mpz_set_ui(c[0],1);
    for (int m=1;m<=N;++m) {
        int n=m-1;
        mpz_mul_ui(fac,fac,m);
        if (m&1) mpz_neg(H[0][m],fac); else mpz_set(H[0][m],fac);
        mpz_set_ui(b,1);
        for (int i=1;i<=n/2;++i) {
            mpz_set(last,b);
            mpz_mul_ui(b,b,n-i+1);
            mpz_divexact_ui(b,b,i);
            mpz_mul(c[i],b,b);
            mpz_sub(last,b,last);
            mpz_mul(d[i],last,last);
        }
        for (int k=1;k<m;++k) {
            mpz_t *A=H[k-1], *B=H[k], *C=H[k+1];
            mpz_ptr v=B[m];
            mpz_add(v,A[n],C[n]);
            mpz_submul_ui(v,B[n],2);
            if (2*k+2>n) continue;
            for (int i=k;i<=n/2;++i) {
                int s=n-i;
                mpz_mul(t,A[i],C[s]);
                if (i!=s) {
                    mpz_addmul(t,C[i],A[s]);
                    mpz_mul(p,B[i],B[s]);
                    mpz_mul_2exp(p,p,1);
                    mpz_sub(t,t,p);
                } else {
                    mpz_submul(t,B[i],B[i]);
                }
                mpz_addmul(v,c[i],t);
                if (i>k) {
                    mpz_mul(p,B[i],B[m-i]);
                    mpz_submul(v,d[i],p);
                }
            }
        }
        if (m==10 || m==512 || m==768 || m==1024) emit(m,fac);
        if (m%128==0) { printf("THROUGH %d\n",m); fflush(stdout); }
    }
    return 0;
}
"""

S = 1 << 192
D = 10**9

def exact(a):
    j = 0
    while True:
        t = [0] + a + [0]
        prod = [t[k-1]*t[k+1] for k in range(1,len(a)+1)]
        sq = [x*x for x in a]
        if all(x >= 3*y for x,y in zip(sq,prod)):
            return j
        b = [x-y for x,y in zip(sq,prod)]
        if min(b) < 0:
            k = next(i+1 for i,x in enumerate(b) if x<0)
            print("NEGATIVE n,k,order",len(a),k,j+1,"triple",*t[k-1:k+2],
                  "difference",b[k-1],flush=True)
            raise SystemExit
        a, j = b, j+1

def certify(a):
    n = len(a)
    assert a[0]==a[-1]==1 and min(a)>0 and sum(a)==factorial(n)
    assert a[1]+1==comb(2*n,n)//(n+1) and a[-2]==(n-1)**2
    if n==10:
        assert a==[1,16795,569794,1604098,1100902,296326,38281,2521,81,1]
    lo, hi = [0]*n, [0]*n
    for i in range(1,n-1):
        q,r = divmod(S*a[i-1]*a[i+1],a[i]**2)
        lo[i],hi[i] = q,q+bool(r)
    path, neighbors = [], []
    while True:
        m = max(hi)
        i = hi.index(m)
        unique = lo[i] > max(hi[:i]+hi[i+1:])
        path.append((i+1,unique,D*max(lo)//S,(D*m+S-1)//S))
        neighbors.append(tuple((D*lo[t]//S,(D*hi[t]+S-1)//S) for t in (i-1,i,i+1)))
        if 3*m<=S:
            print("CERTIFIED",n,"order",len(path)-1,
                  "(k,unique,lower,upper) for 10^9 max u:",path,
                  "initial and final neighboring triples:",neighbors[0],neighbors[-1],
                  "seconds",round(monotonic()-start,2),flush=True)
            return
        if m>=S:
            print("interval touches 1; exact retirement",n,exact(a),flush=True)
            return
        l, h = [0]*n,[0]*n
        for i in range(1,n-1):
            x,y = lo[i],hi[i]
            l[i] = x*x*(S-hi[i-1])*(S-hi[i+1])//(S*(S-x)**2)
            den = S*(S-y)**2
            h[i] = (y*y*(S-lo[i-1])*(S-lo[i+1])+den-1)//den
        lo,hi = l,h

with tempfile.TemporaryDirectory() as td:
    source, exe = Path(td)/"toda.c", Path(td)/"toda"
    source.write_text(src)
    if not cc:
        print("No C compiler available")
    else:
        build = subprocess.run([cc,"-O3","-std=c11",str(source),"-lgmp","-o",str(exe)],
                               capture_output=True,text=True)
        if build.returncode:
            print(build.stderr[:2000])
        else:
            with subprocess.Popen([str(exe)],stdout=subprocess.PIPE,text=True) as proc:
                for line in proc.stdout:
                    tag,num = line.split()
                    n = int(num)
                    if tag=="ROW":
                        certify([int(next(proc.stdout),16) for _ in range(n)])
                    else:
                        print(tag,n,"seconds",round(monotonic()-start,2),flush=True)
                assert proc.wait()==0
```
