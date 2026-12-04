```python
import ctypes
import math
import operator
import shutil
import subprocess
import sys
import tempfile
import time
from pathlib import Path

import numpy as np
from sympy import prevprime

sys.set_int_max_str_digits(0)
start = time.monotonic()
N, LO = 104**2 // 9, 505
J = math.isqrt(15*N) + 2
SCALE = 10**30
tilts = [(4, 1), (9, 1), (129, 10)]

# For m=d+1, the Toda numerator pairs i<m-i with weight (m-2i)^2.
# This is m^2 times the half-convolution of f with f, minus four
# times the half-convolution of theta(f) with theta(f).
src = r"""
#include <stdint.h>
#include <string.h>
typedef uint32_t U;
typedef uint64_t V;
static U power(U a, U e, U p) {
    V r=1, x=a;
    for (; e; e>>=1, x=x*x%p) if(e&1) r=r*x%p;
    return (U)r;
}
void residues(U p, int N, int lo, int J, U *out) {
    enum { CAP=1400 };
    U buf[3][CAP]={{0}}, fac[CAP], w[CAP];
    V s[CAP], t[CAP], den[CAP];
    U *prev=buf[0], *f=buf[1], *g=buf[2];
    int L=N+J-1;
    prev[0]=fac[0]=1;
    for(int i=1;i<=L;i++) fac[i]=(V)fac[i-1]*i%p;
    U u=power(fac[L],p-2,p);
    for(int i=L;i>=0;i--) {
        f[i]=(V)u*u%p;
        u=(V)u*i%p;
    }
    for(int n=lo;n<=N;n++) out[(n-lo)*(J+1)]=0;
    for(int j=1;j<=J;j++,L--) {
        for(int n=lo;n<=N;n++)
            out[(n-lo)*(J+1)+j]=(V)f[n]*fac[n]%p*fac[n]%p;
        if(j==J) break;
        memset(s,0,(L+1)*sizeof(V));
        memset(t,0,(L+1)*sizeof(V));
        memset(den,0,(L+1)*sizeof(V));
        for(int i=0;i<=L;i++) w[i]=(V)i*f[i]%p;
        for(int i=0;2*i<L;i++) {
            V a=f[i], b=w[i];
            for(int v=i+1;v<=L-i;v++) {
                s[v+i]+=a*f[v];
                t[v+i]+=b*w[v];
            }
        }
        for(int d=0;d<L;d++) {
            V m=d+1;
            U q=(m*m*(s[m]%p)+5ULL*p-4*(t[m]%p)-(den[d]%p))%p;
            g[d]=q;
            if(j>1) for(int v=1;v<L-d;v++) den[d+v]+=(V)q*prev[v];
        }
        U *old=prev; prev=f; f=g; g=old;
    }
}
"""

facN = math.factorial(N)
primes, M, p = [], 1, 2**26
while M <= facN:
    p = int(prevprime(p))
    primes.append(p)
    M *= p
assert N+J < 1400 and (N+J)*primes[0]**2 < 2**64
print("N,J,number of primes,CRT bits,factorial bits:",
      N, J, len(primes), M.bit_length(), facN.bit_length(), flush=True)

with tempfile.TemporaryDirectory() as td:
    c, so = Path(td)/"toda.c", Path(td)/"toda.so"
    c.write_text(src)
    cc = shutil.which("cc") or shutil.which("gcc") or shutil.which("clang")
    if not cc:
        raise RuntimeError("No native C compiler for the modular convolution loop")
    args = [cc, "-O3", "-std=c99", "-shared", "-fPIC", str(c), "-o", str(so)]
    r = subprocess.run(args + ["-march=native"], capture_output=True)
    if r.returncode:
        subprocess.run(args, check=True)
    kernel = ctypes.CDLL(str(so)).residues
    kernel.argtypes = [ctypes.c_uint32, ctypes.c_int, ctypes.c_int, ctypes.c_int,
                       ctypes.c_void_p]
    kernel.restype = None
    R = np.empty((len(primes), N-LO+1, J+1), dtype=np.uint32)
    for i, p in enumerate(primes):
        kernel(p, N, LO, J, R[i].ctypes.data)
        if i in (0, len(primes)//2, len(primes)-1):
            print("residue tables", i+1, "elapsed", round(time.monotonic()-start, 2),
                  flush=True)

# Grouped CRT: use the full-product inverse on each prime, then add
# each group's representative multiplied by its complementary product.
blocks = []
for i in range(0, len(primes), 16):
    group = primes[i:i+16]
    B = math.prod(group)
    weights = [(B//p)*pow(M//p, -1, p) for p in group]
    blocks.append((i, B, M//B, weights))

def crt(v):
    return sum(co * (sum(map(operator.mul, v[i:i+len(w)], w)) % b)
               for i, b, co, w in blocks) % M

def eligible(n, k):
    h = k-1
    if n <= 512 or k**6 <= n or (h >= 64 and h*h >= 15*n):
        return False
    if n == 1024 and k >= 64:
        return False
    m = math.isqrt((n-1)//15)
    if n == 15*m*m+1 and k == 15*m+1:
        return False
    if (n, k) == (729, 56):
        return False
    # In this size range the even and Pell families are already lemma-covered.
    return True

# Record = (floor of scaled gap, D, P_k^2, n, k).
def cmp(x, y):
    if x[0] != y[0]:
        return 1 if x[0] > y[0] else -1
    v = x[1]*y[2] - y[1]*x[2]
    return (v > 0) - (v < 0)

def desc(x):
    return None if x is None else (x[3], x[4], 15*x[3]-(x[4]-1)**2, x[0])

best, totals = {}, {}
def observe(label, x):
    totals[label] = totals.get(label, 0) + 1
    if label not in best or cmp(x, best[label]) < 0:
        best[label] = x

crossings = {t: [] for t in tilts}
seen = {t: set() for t in tilts}
prev_path, trends = {}, {}
prev_signs, prev_row = {}, {}
nonpositive = 0
factorial = math.factorial(LO-1)
for n in range(LO, N+1):
    factorial *= n
    if n < 513 and n != 505:
        continue
    vectors = R[:, n-LO, :].T
    if n == 505:
        a, b, c, d = [crt(vectors[k].tolist()) for k in (86, 87, 88, 89)]
        q = c-b
        result = SCALE*(q*q-(b-a)*(d-c))//(q*q)
        assert result == 28065582793467522526473341872
        print("logged exact regression:", result, flush=True)
        continue
    C = [crt(v) for v in vectors.tolist()]
    assert C[0] == 0 and C[1] == 1 and C[-1] <= factorial
    P = [0] + [b-a for a, b in zip(C, C[1:])]
    assert min(P[1:]) > 0
    row = {}
    for k in range(2, J):
        if not eligible(n, k):
            continue
        s = P[k]**2
        D = s-P[k-1]*P[k+1]
        x = (SCALE*D//s, D, s, n, k)
        row[k] = x
        observe("all", x)
        if D <= 0:
            nonpositive += 1
            print("NONPOSITIVE n,k,masses,D:", n, k, P[k-1:k+2], D, flush=True)
        h = k-1
        if 88 <= h <= 104 and h*h//15 < n <= h*h//9:
            observe("paths", x)
            observe(h, x)
            cnt = trends.setdefault(h, [0, 0, 0])
            if h in prev_path:
                cnt[cmp(x, prev_path[h])+1] += 1
            prev_path[h] = x
            if (n, k) == (517, 89):
                print("first path center (n,k,slack,floor):", desc(x), flush=True)
    if 513 <= n <= 1023:
        signs = {}
        for a, b in tilts:
            tilt = (a, b)
            sg = [0] + [(v > 0)-(v < 0) for v in
                        (a*P[j+1]-b*P[j] for j in range(1, J))]
            assert sg[-1] < 0 and (J-2)**2 >= 15*n
            signs[tilt] = sg
            if tilt not in prev_signs:
                continue
            for j in range(1, J):
                old = prev_signs[tilt][j]
                if old == sg[j] or old*sg[j] > 0:
                    continue
                crossings[tilt].append((n-1, j, old, sg[j]))
                for rr in (prev_row, row):
                    for k in range(j-1, j+3):
                        if k in rr:
                            x = rr[k]
                            key = x[3:]
                            if key not in seen[tilt]:
                                seen[tilt].add(key)
                                observe(tilt, x)
        prev_signs = signs
    prev_row = row
    if n in (860, 1023, N):
        print("through", n, "tested", totals["all"], "min", desc(best["all"]),
              "path min", desc(best["paths"]), "elapsed",
              round(time.monotonic()-start, 2), flush=True)

print("nonpositive:", nonpositive)
print("fixed paths: h, count, (n,k,slack,floor minimum), [decreases,ties,increases]")
for h in range(88, 105):
    print(h, totals[h], desc(best[h]), trends[h])
print("all fixed paths", totals["paths"], desc(best["paths"]))
for t in tilts:
    print("tilt", t, "crossings (smaller n,j,old sign,new sign)", crossings[t])
    print("distinct eligible neighboring centers, minimum:", len(seen[t]), desc(best.get(t)))
print("distinct crossing-neighborhood centers across tilts:", len(set.union(*seen.values())))
print("all eligible triples:", totals["all"], desc(best["all"]))
```
