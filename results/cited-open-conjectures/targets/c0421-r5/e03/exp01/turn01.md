```python
import ctypes as ct
import hashlib
import math
import shutil
import subprocess
import sys
import tempfile
import time
from collections import Counter
from fractions import Fraction
from pathlib import Path

import numpy as np
from sympy import factorint, primerange

LOW, HIGH = 3, 16384
start = time.monotonic()

# Integer-only batched evaluation of A_r = r! Q_r(c).
# R=65536. red(x) returns x/R modulo p: its numerator is divisible by R,
# and x < 2*p*p implies that one final subtraction suffices.
source = r"""
#include <stdint.h>
typedef uint32_t U;
static inline U red(U x, U p, U ni) {
    U y = (x + ((x*ni)&65535u)*p) >> 16;
    return y >= p ? y-p : y;
}
static inline void row(U n, U p, U ni, U k, U l, int odd,
                       const U *restrict cm, U *restrict a,
                       const U *restrict b, U *restrict hits) {
    if (odd) {
        for (U j=0; j<n; ++j) {
            U u = red(cm[j]*b[j],p,ni);
            a[j] = red(k*u+l*a[j],p,ni);
            hits[j] += (a[j]==0);
        }
    } else {
        for (U j=0; j<n; ++j) {
            a[j] = red(k*b[j]+l*a[j],p,ni);
            hits[j] += (a[j]==0);
        }
    }
}
void scan(U p, U n, U ni, const U *cm, U *a, U *b, U *hits) {
    U R = 65536u%p;
    for (U r=1; r<(p-1)/2; ++r) {
        U k = ((2*r+1)*R)%p, l = ((p-(r*r)%p)*R)%p;
        row(n,p,ni,k,l,r&1,cm,a,b,hits);
        U *tmp=a; a=b; b=tmp;
    }
}
"""
tmp = tempfile.TemporaryDirectory()
kernel = None
cc = shutil.which("cc") or shutil.which("gcc") or shutil.which("clang")
if cc:
    libpath = str(Path(tmp.name) / "legendre.so")
    for opt in (["-march=native"], []):
        proc = subprocess.run(
            [cc, "-O3", "-std=c99", *opt, "-fPIC",
             "-dynamiclib" if sys.platform == "darwin" else "-shared",
             "-x", "c", "-", "-o", libpath],
            input=source, text=True, capture_output=True)
        if proc.returncode == 0:
            lib = ct.CDLL(libpath)
            kernel = lib.scan
            arr = np.ctypeslib.ndpointer(dtype=np.uint32, ndim=1, flags="C_CONTIGUOUS")
            kernel.argtypes = [ct.c_uint32]*3 + [arr]*4
            kernel.restype = None
            break
print("engine:", "integer C kernel" if kernel else "integer NumPy", flush=True)

def hitcounts(p, candidates):
    c = np.array(candidates, dtype=np.uint32)
    a = np.ones_like(c)
    b = a.copy()
    h = np.zeros_like(c)
    if kernel:
        cm = (c * np.uint32(65536)) % np.uint32(p)
        kernel(p, len(c), (-pow(p, -1, 65536)) % 65536, cm, a, b, h)
    else:
        c, a, b = (x.astype(np.int64) for x in (c, a, b))
        for r in range(1, (p-1)//2):
            v = ((2*r+1)*(c*b if r & 1 else b) - (r*r % p)*a) % p
            h += (v == 0)
            a, b = b, v
    return h

def trace_power(s, k, p):
    # Given s=t+t^-1, return t^k+t^-k.
    a, b = 2, s
    for bit in bin(k)[2:]:
        mid = (a*b-s) % p
        a, b = ((mid, (b*b-2) % p) if bit == "1"
                else ((a*a-2) % p, mid))
    return a

def classes(p):
    N, m = p+1, (p-1)//2
    factors = list(factorint(N))
    squares = {i*i % p for i in range(1, m+1)}
    for s in range(p):
        disc = (s*s-4) % p
        if disc and disc not in squares and all(
            trace_power(s, N//q, p) != 2 for q in factors
        ):
            break
    else:
        raise AssertionError(("no generator", p))
    assert trace_power(s, N, p) == 2
    inv = [0, 1] + [0]*(p-2)
    for i in range(2, p):
        inv[i] = p - (p//i)*inv[p % i] % p
    groups = {}
    prev, u = 2, s
    for k in range(1, m+1):
        d = N//math.gcd(k, N)
        c = (u+2)*inv[(u-2) % p] % p
        groups.setdefault(d, []).append(c)
        prev, u = u, (s*u-prev) % p
    assert u == p-2  # exponent N/2, the excluded element -1
    found = {c for cs in groups.values() for c in cs}
    assert len(found) == m and 0 not in found and found.isdisjoint(squares)
    for d, cs in groups.items():
        phi = d
        for q in factors:
            if d % q == 0:
                phi -= phi//q
        assert 2*len(cs) == phi
    return groups

def scalar(p, c):
    m = (p-1)//2
    a = b = fact = numerator = denominator = 1
    zeros = []
    for r in range(1, m):
        a, b = b, ((2*r+1)*(c if r & 1 else 1)*b - r*r*a) % p
        if b == 0:
            zeros.append(r+1)
        fact = fact*(r+1) % p
        numerator = numerator*b % p
        denominator = denominator*fact % p
    return zeros, numerator*pow(denominator, -1, p) % p

def evaluate(p, d, cs):
    h = hitcounts(p, cs)
    if p <= 31:
        for c, nh in zip(cs, h):
            direct = sum(
                sum((-1)**k * math.comb(r,k) * math.comb(2*r-2*k,r)
                    * pow(c,r//2-k,p) for k in range(r//2+1)) % p == 0
                for r in range((p-1)//2+1))
            assert direct == int(nh)
    alive = np.flatnonzero(h == 0)
    c = min((cs[j] for j in alive), default=None)
    H = None
    if c is not None:
        zeros, H = scalar(p, c)
        assert not zeros and H and pow(c, (p-1)//2, p) == p-1
        s = 2*(c+1)*pow(c-1, -1, p) % p
        assert trace_power(s, d, p) == 2
        assert all(trace_power(s, d//q, p) != 2 for q in factorint(d))
    # (order, candidates, zero incidences, distinct hit, least survivor, product Q_r)
    return (d, len(cs), int(h.sum()), len(cs)-len(alive), c, H)

def summary(records):
    if not records:
        return
    print("\nrange", records[0][0], records[-1][0], "primes", len(records))
    print("number of deficient classes per prime:",
          sorted(Counter(sum(x[2] < x[1] for x in xs) for p,xs in records).items()))
    print("class tuple = (d,n,I,distinct_hit,least_survivor,H_m)")
    for slot in (0, 1):
        rows = [(p,xs[slot]) for p,xs in records if len(xs)>slot]
        if not rows:
            continue
        print("slot", slot, "totals (n,I,distinct_hit):",
              tuple(sum(x[i] for p,x in rows) for i in (1,2,3)),
              "nondeficient classes", sum(x[2]>=x[1] for p,x in rows),
              "fully covered", sum(x[1]==x[3] for p,x in rows))
        top = sorted(rows, key=lambda z: (-Fraction(z[1][2], z[1][1]), z[0]))[:3]
        print("highest I/n:", top)
    joint = lambda xs: min(Fraction(x[2],x[1]) for x in xs)
    tight = sorted(records, key=lambda z: (-joint(z[1]), z[0]))[:5]
    print("highest min_d I_d/n_d:", tight)
    absolute = lambda xs: max(x[1]-x[2] for x in xs)
    margin = min(absolute(xs) for p,xs in records)
    mins = [(p,xs) for p,xs in records if absolute(xs) == margin]
    print("minimum max_d(n_d-I_d):", margin, "ties", len(mins), "first five", mins[:5])
    failed = [(p,xs) for p,xs in records if all(x[2]>=x[1] for x in xs)]
    print("incidence hypothesis failures:", failed)
    print("last prime:", records[-1], flush=True)

records = [[], []]
digests = [hashlib.sha256(), hashlib.sha256()]
last = None
for p in primerange(LOW, HIGH+1):
    p = int(p)
    g = classes(p)
    ds = [d for d in (p+1, (p+1)//2) if d > 2]
    selected = [evaluate(p,d,g[d]) for d in ds]
    band = int(p>8192)
    records[band].append((p,selected))
    alltested = selected.copy()
    if all(x[1] == x[3] for x in selected):
        extra = [evaluate(p,d,g[d]) for d in sorted(g) if d not in ds]
        alltested += extra
        print("both proposed classes covered:", p, "remaining:", extra, flush=True)
        if all(x[1] == x[3] for x in alltested):
            certificate = sorted((c, scalar(p,c)[0][0]) for cs in g.values() for c in cs)
            assert len(certificate) == (p-1)//2
            print("PAPER COUNTEREXAMPLE:", p, certificate, flush=True)
    for d,n,I,h,c,H in alltested:
        digests[band].update(f"{p},{d},{n},{I},{h},{c},{H}\n".encode("ascii"))
    last = p
    if p == 8191:
        print("completed lower band", round(time.monotonic()-start,1), "seconds", flush=True)
    if time.monotonic()-start > 255:
        break

for band in (0,1):
    if records[band]:
        summary(records[band])
        print("SHA256 of class certificate rows:", digests[band].hexdigest(), flush=True)
print("last completed prime", last, "elapsed seconds", round(time.monotonic()-start,1))
tmp.cleanup()
```
