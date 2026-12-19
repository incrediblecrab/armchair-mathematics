```python
import ctypes as ct
import math
import os
import shutil
import subprocess
import tempfile
from pathlib import Path

import numpy as np
from sympy import prevprime

T = (41, 43, 45, 47)
sizes = [8] + [12*t + delta for t in T for delta in (-1, 0, 1)]
K, N = 234, 565
source = r"""
#include <stdint.h>
typedef uint32_t u32;
typedef uint64_t u64;
enum { K=234, M=565+234 };

int table(u32 p, const int *sizes, int rows, u32 *out) {
    u32 buf[3][M+1] = {{0}};
    u32 *b=buf[0], *a=buf[1], *c=buf[2];
    u32 inv[M+1], fac[M+1], fi[M+1], fi2[M+1], w1[M+1], w2[M+1];
    inv[1]=1; fac[0]=fi[0]=fi2[0]=1; b[0]=1;
    for (int i=1;i<=M;i++) {
        if (i>1) inv[i]=p-(u64)(p/i)*inv[p%i]%p;
        fac[i]=(u64)fac[i-1]*i%p;
        fi[i]=(u64)fi[i-1]*inv[i]%p;
        fi2[i]=(u64)fi[i]*fi[i]%p;
        b[i]=(i&1) ? p-fi[i] : fi[i];
    }
    /* A_k = exp(-z) F_k; b=A_0, a=A_1. */
    for (int n=0;n<=M;n++) {
        u64 s=0;
        for (int i=0;i<=n;i++) s+=(u64)b[n-i]*fi2[i];
        a[n]=s%p;
    }
    for (int k=1;k<=K;k++) {
        int top=M+1-k;
        if (a[0]!=1 || a[k+1]!=p-fi2[k+1]) return k;
        for (int r=0;r<rows;r++) {
            int n=sizes[r];
            u64 s=fi[n];
            for (int i=k+1;i<=n;i++) s+=(u64)a[i]*fi[n-i];
            out[r*K+k-1]=((s%p)*fac[n]%p)*fac[n]%p;
        }
        if (k==K) break;
        for (int i=k+1;i<=top;i++) {
            w1[i]=(u64)i*a[i]%p;
            w2[i]=(u64)i*w1[i]%p;
        }
        /* c*b = a^2 + a*(z*a')' - z*(a')^2.
           The first nonconstant degrees of b,a,c are k,k+1,k+2.
           Each uint64 accumulator is below 3*(M+1)*p^2 < 2^64. */
        c[0]=1;
        for (int n=1;n<top;n++) {
            u64 pos=2ULL*a[n]+(u64)(n+1)*(n+1)*a[n+1], neg=b[n];
            for (int i=k+1,j=n-i;j>=k+1;i++,j--)
                pos+=(u64)a[i]*a[j];
            for (int i=k+1,j=n+1-i;j>=k+1;i++,j--) {
                pos+=(u64)a[i]*w2[j];
                neg+=(u64)w1[i]*w1[j];
            }
            for (int i=k,j=n-i;j>=k+2;i++,j--)
                neg+=(u64)b[i]*c[j];
            c[n]=(pos%p+p-neg%p)%p;
            if (n<=k+1 && c[n]) return -k;
        }
        u32 *tmp=b; b=a; a=c; c=tmp;
    }
    return 0;
}
"""

dims = np.array(sizes, dtype=np.int32)
residues = np.empty((len(sizes), K), dtype=np.uint32)
U = [[0]*K for n in sizes]
bound = math.factorial(N)
modulus, prime, rounds = 1, 1 << 25, 0

with tempfile.TemporaryDirectory() as td:
    src, lib = Path(td)/"table.c", Path(td)/"table.so"
    src.write_text(source)
    subprocess.run([shutil.which("cc") or "gcc", "-O3", "-march=native",
                    "-std=c99", "-shared", "-fPIC", str(src), "-o", str(lib)],
                   check=True)
    table = ct.CDLL(os.fspath(lib)).table
    table.argtypes = [ct.c_uint32, ct.c_void_p, ct.c_int, ct.c_void_p]
    table.restype = ct.c_int
    while modulus <= bound:
        prime = int(prevprime(prime))
        err = table(prime, dims.ctypes.data, len(sizes), residues.ctypes.data)
        assert err == 0, (prime, err)
        inv = pow(modulus, -1, prime)
        for row, rr in zip(U, residues.tolist()):
            for j, r in enumerate(rr):
                row[j] += modulus * (((r-row[j]) * inv) % prime)
        modulus *= prime
        rounds += 1

P = {}
for n, row in zip(sizes, U):
    assert row[0] == 1 and row[1] == math.comb(2*n, n)//(n+1)
    assert all(x <= y for x, y in zip(row, row[1:]))
    assert row[-1] <= math.factorial(n)
    P[n] = [0] + [y-x for x, y in zip([0]+row, row)]
assert P[8][1:9] == [1,1429,14337,17557,6105,841,49,1]
assert not any(P[8][9:])
print("CRT primes:", rounds, "modulus bits:", modulus.bit_length(),
      "565! bits:", bound.bit_length())

def rect(k, h):
    f, rem = divmod(math.factorial(k*h)*math.prod(math.factorial(i) for i in range(h)),
                    math.prod(math.factorial(k+i) for i in range(h)))
    assert not rem
    return f*f

def splits(a, b, d):
    return [k for k in range(1, d) if a % k == 0 and b % (d-k) == 0]

print("t s d sign(D) floor(10^12 D/B) e=floor(log10(|D|/E)) "
      "floor(1000 |D|/(E*10^e)) D_mod E_mod (D+E)_mod ; modulus=1000000007")
for t in T:
    s, d = 12*t, 5*t
    assert splits(s-1, s+1, d) == []
    ks = splits(s, s, d)
    assert ks == [t, 2*t, 3*t, 4*t]
    E = sum(rect(k, s//k)*rect(d-k, s//(d-k)) for k in ks)
    B = sum(P[s][i]*P[s][d-i] for i in range(1, d))
    D = sum(P[s-1][i]*P[s+1][d-i] for i in range(1, d)) - B
    R = D+E
    e, mant = None, None
    if D:
        a, b = abs(D), E
        e = len(str(a))-len(str(b))
        if a*10**max(-e,0) < b*10**max(e,0):
            e -= 1
        mant = (1000*a*10**max(-e,0))//(b*10**max(e,0))
        assert 1000 <= mant < 10000
    q = 1000000007
    print(t, s, d, (D>0)-(D<0), 10**12*D//B, e, mant, D%q, E%q, R%q)
    if R < E:
        print("COUNTEREXAMPLE: m=n=", s, "degree=", d, "exact coefficient=", D)
```
