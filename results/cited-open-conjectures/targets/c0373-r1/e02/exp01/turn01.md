```python
import ctypes as ct
import itertools
import math
import operator
import pathlib
import subprocess
import tempfile
import time

import numpy as np
from sympy import prevprime

N = 400
start = time.monotonic()
source = r"""
#include <stdint.h>
#include <string.h>

typedef uint32_t U;
typedef uint64_t W;
static U power(U x, U e, U p) {
    W a = 1, b = x;
    while (e) {
        if (e & 1) a = a*b % p;
        b = b*b % p;
        e >>= 1;
    }
    return (U)a;
}

/* q=x^2, F_k=e^{-q}U_k. Jacobi condensation on Gessel's
   two-variable Toeplitz determinant gives
   F_{k+1}F_{k-1}=F_k^2+F_k(qF_k')'-q(F_k')^2.
   F_k=1+O(q^{k+1}), since u_k(m)=m! for m<=k. */
int counts(int N, U p, U *out) {
    int H = 2*N;
    U f[H+1], inv[H+1], inv2[H+1], t0[H+1], t1[H+1], t2[H+1];
    U d1[H+1], d2[H+1], diff[N+1];
    U *B=t0, *A=t1, *C=t2;
    f[0]=1;
    for (int i=1;i<=H;i++) f[i]=(W)f[i-1]*i%p;
    inv[H]=power(f[H],p-2,p);
    for (int i=H;i;i--) inv[i-1]=(W)inv[i]*i%p;
    for (int i=0;i<=H;i++) {
        inv2[i]=(W)inv[i]*inv[i]%p;
        B[i]=(i&1) ? p-inv[i] : inv[i];
    }
    for (int m=0;m<=H;m++) {
        W s=0;
        for (int i=0;i<=m;i++) s+=(W)B[i]*inv2[m-i];
        A[m]=s%p;
    }
    for (int k=1;k<=N;k++) {
        /* (n!)^2 [q^n] e^q (F_k-F_{k-1}) */
        for (int i=k;i<=N;i++) {
            U x=A[i]+p-B[i];
            diff[i]=(x>=p) ? x-p : x;
        }
        for (int n=k;n<=N;n++) {
            W s=0;
            for (int i=k;i<=n;i++) s+=(W)diff[i]*inv[n-i];
            out[n*(N+1)+k]=((s%p)*f[n]%p)*f[n]%p;
        }
        if (k==N) break;
        int h=2*N-k-1;
        for (int i=k+1;i<=h+1;i++) {
            d1[i]=(W)i*A[i]%p;
            d2[i]=(W)i*d1[i]%p;
        }
        memset(C,0,(h+1)*sizeof(U));
        C[0]=1;
        for (int m=k;m<=h;m++) {
            W pos=2*A[m]+d2[m+1], neg=B[m];
            for (int i=k+1;i<=m-k-1;i++)
                pos+=(W)A[i]*A[m-i];
            for (int i=k+1;i<=m-k;i++) {
                int j=m+1-i;
                pos+=(W)A[i]*d2[j];
                neg+=(W)d1[i]*d1[j];
            }
            for (int i=k;i<=m-k-2;i++)
                neg+=(W)B[i]*C[m-i];
            C[m]=(pos%p+p-neg%p)%p;
            if (m<=k+1 && C[m]!=0) return k;
        }
        U *tmp=B; B=A; A=C; C=tmp;
    }
    return 0;
}

#ifdef WITH_GMP
#include <gmp.h>
int certify(int n, const char **row, int *bad) {
    mpz_t a[n+2], b[n+2], s, t;
    unsigned long head[n+2];
    long shift[n+2];
    for (int i=0;i<n+2;i++) {
        mpz_init(a[i]); mpz_init(b[i]);
        if (i>0 && i<=n) mpz_set_str(a[i],row[i-1],10);
    }
    mpz_init(s); mpz_init(t);
    int result=0;
    for (int r=0;;r++) {
        int good=1;
        for (int i=1;i<=n;i++) {
            long bits=(long)mpz_sizeinbase(a[i],2);
            shift[i]=bits>24 ? bits-24 : 0;
            mpz_fdiv_q_2exp(s,a[i],shift[i]);
            head[i]=mpz_get_ui(s);
        }
        for (int i=2;i<n;i++) {
            /* Rigorous shortcut: lower bound on center square versus
               upper bound on three times the neighbor product. */
            mpz_set_ui(s,head[i]); mpz_mul_ui(s,s,head[i]);
            mpz_set_ui(t,head[i-1]+1);
            mpz_mul_ui(t,t,3*(head[i+1]+1));
            long e=2*shift[i]-shift[i-1]-shift[i+1];
            if (e>=0) mpz_mul_2exp(s,s,e); else mpz_mul_2exp(t,t,-e);
            if (mpz_cmp(s,t)>=0) continue;
            mpz_mul(s,a[i],a[i]);
            mpz_mul(t,a[i-1],a[i+1]); mpz_mul_ui(t,t,3);
            if (mpz_cmp(s,t)<0) { good=0; break; }
        }
        if (good) { result=r; break; }
        for (int i=1;i<=n;i++) {
            mpz_mul(b[i],a[i],a[i]);
            mpz_submul(b[i],a[i-1],a[i+1]);
            if (mpz_sgn(b[i])<0) {
                *bad=i; result=-(r+1); goto done;
            }
        }
        for (int i=1;i<=n;i++) mpz_swap(a[i],b[i]);
    }
done:
    for (int i=0;i<n+2;i++) { mpz_clear(a[i]); mpz_clear(b[i]); }
    mpz_clear(s); mpz_clear(t);
    return result;
}
#endif
"""

def python_certify(row):
    try:
        from gmpy2 import mpz
    except ImportError:
        mpz = int
    a = [mpz(0), *map(mpz, row), mpz(0)]
    r = 0
    while True:
        good = True
        h = []
        for v in a:
            e = max(0, v.bit_length()-24)
            h.append((int(v >> e), e))
        for i in range(2, len(a)-2):
            (u, eu), (v, ev), (w, ew) = h[i-1:i+2]
            d = 2*ev-eu-ew
            if (v*v << max(d, 0)) >= (3*(u+1)*(w+1) << max(-d, 0)):
                continue
            if a[i]*a[i] < 3*a[i-1]*a[i+1]:
                good = False
                break
        if good:
            return r, 0
        r += 1
        a = [mpz(0), *(v*v-u*w for u,v,w in zip(a,a[1:],a[2:])), mpz(0)]
        for i,v in enumerate(a):
            if v < 0:
                return -r, i

with tempfile.TemporaryDirectory() as td:
    path = pathlib.Path(td)
    src, lib = path/"gessel.c", path/"gessel.so"
    src.write_text(source)
    cmd = ["cc", "-O3", "-std=c99", "-shared", "-fPIC", str(src), "-o", str(lib)]
    build = subprocess.run(cmd + ["-DWITH_GMP", "-lgmp"], capture_output=True)
    gmp = build.returncode == 0
    if not gmp:
        subprocess.run(cmd, check=True)
    dll = ct.CDLL(str(lib))
    dll.counts.argtypes = [ct.c_int, ct.c_uint32, ct.c_void_p]
    if gmp:
        dll.certify.argtypes = [ct.c_int, ct.POINTER(ct.c_char_p), ct.POINTER(ct.c_int)]
    primes, M, p = [], 1, 1 << 26
    while M <= math.factorial(N):
        p = int(prevprime(p))
        primes.append(p)
        M *= p
    # At most 2*(2N+1) products below 2^52 enter either unsigned accumulator.
    assert 2*(2*N+1)*(max(primes)-1)**2 + 3*max(primes) < 2**64
    res = np.zeros((len(primes), N+1, N+1), dtype=np.uint32)
    for j,p in enumerate(primes):
        assert dll.counts(N, p, res[j].ctypes.data) == 0
    weights = [(M//p)*pow(M//p, -1, p) for p in primes]
    print("Gessel residues ready:", len(primes), "primes;", M.bit_length(),
          "modulus bits; GMP:", gmp, "seconds:", round(time.monotonic()-start), flush=True)

    orders = []
    for n in itertools.chain([10, 128], range(129, N+1)):
        row = [sum(map(operator.mul, weights, rs)) % M
               for rs in res[:, n, 1:n+1].T.tolist()]
        assert min(row)>0 and sum(row)==math.factorial(n)
        assert row[0]==row[-1]==1 and row[-2]==(n-1)**2
        assert row[1]==math.comb(2*n,n)//(n+1)-1
        if n==10:
            assert row==[1,16795,569794,1604098,1100902,382381-100,38281,2521,81,1] or \
                   row==[1,16795,569794,1604098,1100902,296326,38281,2521,81,1]
        if gmp:
            encoded = (ct.c_char_p*n)(*(str(v).encode() for v in row))
            bad = ct.c_int()
            r = dll.certify(n, encoded, ct.byref(bad))
            k = bad.value
        else:
            r,k = python_certify(row)
        if r < 0:
            print("NEGATIVE n,k,order:", n,k,-r, flush=True)
            print("Original stencil (zero padded):",
                  [row[i-1] if 1<=i<=n else 0 for i in range(k+r,k-r+1)])
            break
        if n in (10,128):
            assert r=={10:1,128:5}[n]
            continue
        if not orders or r!=orders[-1][1] or n%50==0:
            print("n, first certifying order:", n,r, flush=True)
        orders.append((n,r))
    runs = []
    for r, group in itertools.groupby(orders, key=operator.itemgetter(1)):
        ns = [n for n,_ in group]
        runs.append((ns[0],ns[-1],r))
    print("Inclusive (first n, last n, first certifying order):", runs)
    print("Certified rows:", len(orders), "original entries:", sum(n for n,_ in orders))
```
