```python
from ctypes import CDLL, c_int, c_uint64
from math import prod
from pathlib import Path
from tempfile import TemporaryDirectory
import shutil
import subprocess
import numpy as np
from sympy import Poly, Symbol, isprime, primerange

z = Symbol("z")

def eligible(k, count):
    m = prod(map(int, primerange(3, 2*k + 1)))
    p = next(1 + t*m for t in range(8) if (1 + t*m) % 8 == 3)
    ans = []
    while len(ans) < count:
        if p > 2*k and isprime(p):
            ans.append(p)
        p += 8*m
    return ans

def h_gcd(f, n, one, Z):
    h, x, e = one, Z.rem(f), n
    while e:
        if e & 1:
            h = (h*x).rem(f)
        x = (x*x).rem(f)
        e >>= 1
    return f.gcd(h + one)

kernel = r"""
#include <stdint.h>
static inline uint64_t red(uint64_t t, uint64_t p, uint64_t m, int s) {
    uint64_t v = t - ((t*m) >> s)*p;
    return v >= p ? v-p : v;
}
void finish(int n, int k, uint64_t p, uint64_t m, int s,
            const uint64_t *c, uint64_t *u, uint64_t *v,
            const uint64_t *coef, uint64_t *hits) {
    for (int j=0; j<n; j+=1024) {
        int len = n-j < 1024 ? n-j : 1024;
        uint64_t *a=u+j, *b=v+j;
        for (int r=k; r<n; ++r) {
            uint64_t h=coef[r];
            if (r & 1) {
                for (int i=0; i<len; ++i) {
                    a[i]=red(c[j+i]*b[i]+h*a[i],p,m,s);
                    hits[j+i]+=(a[i]==0);
                }
            } else {
                for (int i=0; i<len; ++i) {
                    a[i]=red(b[i]+h*a[i],p,m,s);
                    hits[j+i]+=(a[i]==0);
                }
            }
            uint64_t *tmp=a; a=b; b=tmp;
        }
    }
}
"""

def experiment(k, p, finish):
    n = (p-1)//2
    one, Z = Poly(1, z, modulus=p), Poly(z, z, modulus=p)
    a = b = covered = one
    gs = []
    for r in range(1, k):
        a, b = b, (2*r+1)*(Z*b if r & 1 else b) - r*r*a
        d = b.degree()
        rp = (-1)**d * int(b.TC()) * pow(int(b.LC()), -1, p) % p
        assert pow(rp, n, p) == (-1)**d % p
        g = h_gcd(b, n, one, Z)
        gs.append(g)
        covered = covered.lcm(g)
    row = [g.degree() for g in gs]
    I, W, D = sum(row), n-covered.degree(), k*k//4

    nr = np.ones(p, dtype=bool)
    nr[0] = False
    nr[np.arange(1, n+1, dtype=np.int64)**2 % p] = False
    c = np.flatnonzero(nr).astype(np.uint64)
    assert c.size == n

    def evaluate(f):
        v = np.zeros_like(c)
        for t in f.all_coeffs():
            v = (v*c + int(t) % p) % p
        return v

    hits = np.zeros_like(c)
    for g in gs:
        hits += evaluate(g) == 0
    assert int(hits.sum()) == I and np.count_nonzero(hits == 0) == W

    # Monic normalization gives M_{r+1}=Z^(r%2) M_r + coef[r] M_{r-1}.
    u, v = evaluate(a.monic()), evaluate(b.monic())
    coef = np.zeros(n, dtype=np.uint64)
    for r in range(k, n):
        coef[r] = -r*r*pow((2*r-1)*(2*r+1), -1, p) % p
    # For 0 <= t < 2*p^2, floor(t*m/2^s) misses floor(t/p) by at most 1.
    s = (2*p*p).bit_length()
    m = (1 << s)//p
    assert 2*p*p*m < 2**64
    if finish is not None:
        finish(n, k, p, m, s, c, u, v, coef, hits)
    else:
        for r in range(k, n):
            t = (c*v if r & 1 else v) + coef[r]*u
            u, v = v, t % p
            hits += v == 0

    I_full, W_full = int(hits.sum()), int(np.count_nonzero(hits == 0))
    witness = product_Q = None
    if W_full:
        witness = int(c[hits == 0][0])
        assert pow(witness, n, p) == p-1
        a = b = product_Q = 1
        for r in range(1, n):
            a, b = b, ((2*r+1)*(witness if r & 1 else 1)*b-r*a)*pow(r+1,-1,p) % p
            product_Q = product_Q*b % p
        assert product_Q
    print(k, p, n, row, D, I, W, D-I, I-(n-W), I_full,
          I_full-(n-W_full), W_full, witness, product_Q, flush=True)
    return I_full, W_full, witness, product_Q

with TemporaryDirectory() as td:
    cc = shutil.which("cc")
    finish = None
    if cc:
        so = Path(td)/"rows.so"
        subprocess.run([cc, "-O3", "-march=native", "-shared", "-fPIC",
                        "-x", "c", "-", "-o", str(so)],
                       input=kernel, text=True, check=True)
        finish = CDLL(str(so)).finish
        arr = np.ctypeslib.ndpointer(dtype=np.uint64, ndim=1, flags="C_CONTIGUOUS")
        finish.argtypes = [c_int, c_int, c_uint64, c_uint64, c_int] + [arr]*5
        finish.restype = None
    print("k p n gcd_degrees D_k I_k W_k slot_loss prefix_repeats I_n full_repeats W_n least_c product_Q", flush=True)
    assert experiment(5, 211, finish) == (68, 51, 2, 78)
    for p in eligible(6, 6)[3:]:
        experiment(6, p, finish)
    p = eligible(8, 1)[0]
    assert p == eligible(7, 1)[0] == 330331
    experiment(8, p, finish)
```
