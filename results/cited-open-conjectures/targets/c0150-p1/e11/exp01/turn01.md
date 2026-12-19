```python
import os
for var in ("OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "OMP_NUM_THREADS",
            "VECLIB_MAXIMUM_THREADS", "BLIS_NUM_THREADS"):
    os.environ[var] = "1"

import ctypes
import hashlib
import itertools as it
import math
import shutil
import subprocess
import sys
import tempfile
import time
from bisect import bisect_right
from collections import defaultdict
from functools import cache
from pathlib import Path
import numpy as np

start = time.monotonic()
p = 2**61 - 1
w = [0] + [pow(1 - 2**j, -1, p) for j in range(1, 29)]
first_batch = 0

def partitions(n, lo=1):
    if n == 0:
        yield ()
    for s in range(lo, n + 1):
        for rest in partitions(n - s, s):
            yield (s,) + rest

def convolution(a, b, mod):
    out = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i+j] += x*y
    return [x % mod for x in out]

roots = [[] for _ in range(15)]
kids, H, leaves, twos = [], [], [], []
for n in range(1, 15):
    for part in partitions(n-1):
        choices = [it.combinations_with_replacement(roots[s], len(tuple(g)))
                   for s, g in it.groupby(part)]
        for blocks in it.product(*choices):
            ch = tuple(it.chain.from_iterable(blocks))
            a = [1]  # P_R(z)/z
            for v in ch:
                a = convolution(a, H[v], p)
            f = sum(x*w[j] for j, x in enumerate(a, 1)) % p
            roots[n].append(len(kids))
            kids.append(ch)
            H.append((f,) + tuple(-x for x in a))
            leaves.append(sum(leaves[v] for v in ch) + (not ch))
            # With the parent edge present, each leaf with a degree-two
            # parent corresponds to one rooted fringe subtree of order two.
            twos.append(sum(twos[v] for v in ch) + (n == 2))

assert len(roots[14]) == 32973
counts = [1] + [0]*27
for s in range(1, 14):
    c = len(roots[s])
    counts = [sum(counts[k-s*j]*math.comb(c+j-1, j)
                  for j in range(k//s+1)) for k in range(28)]
assert counts[27] == 1479817181
print("rooted counts:", [len(r) for r in roots[1:]],
      "unique-centroid multiset count (not yet screened):", counts[27], flush=True)

groups = defaultdict(list)
for r in roots[14]:
    groups[leaves[r], twos[r]].append(r)

P, W = {}, {}
for key, ids in groups.items():
    rows, dual = [], []
    for r in ids:
        a = [-x for x in H[r][1:]]
        rows.append(a)
        # Dotting this row with P_B gives F_A F_B - L(P_A P_B).
        dual.append([(H[r][0]*w[j] - sum(x*w[i+j] for i, x in enumerate(a, 1))) % p
                     for j in range(1, 15)])
    P[key] = np.asarray(rows, dtype=np.uint64)
    W[key] = np.asarray(dual, dtype=np.uint64)

tasks = defaultdict(list)
for a, b in it.combinations_with_replacement(sorted(groups), 2):
    m, n = len(groups[a]), len(groups[b])
    length = m*(m+1)//2 if a == b else m*n
    tasks[a[0]+b[0], a[1]+b[1]].append((a, b, length))
sizes = {key: sum(t[2] for t in ts) for key, ts in tasks.items()}
assert sum(sizes.values()) == 543625851
largest = max(sizes, key=sizes.get)
print("balanced batches:", len(tasks), "largest:", largest, sizes[largest], flush=True)

src = r"""
#include <stdint.h>
void joins(const uint64_t *a,int m,const uint64_t *b,int n,int triangular,uint64_t *out){
    const uint64_t M = (((uint64_t)1)<<61)-1;
    for(int i=0;i<m;i++) for(int j=triangular?i:0;j<n;j++){
        __uint128_t s=0;
        for(int k=0;k<14;k++) s+=(__uint128_t)a[14*i+k]*b[14*j+k];
        uint64_t t=((uint64_t)s&M)+((uint64_t)(s>>61)&M)+(uint64_t)(s>>122);
        t=(t&M)+(t>>61);
        *out++=t>=M?t-M:t;
    }
}
"""

def numpy_joins(a, b, tri, out):
    # All floating-point dot products here are integers below 2^48,
    # including the sums along each limb diagonal.
    mask = (1 << 21)-1
    bt = [np.ascontiguousarray(((b >> (21*k)) & mask).T, dtype=np.float64)
          for k in range(3)]
    pos = 0
    for i in range(0, len(a), 48):
        block = a[i:i+48]
        at = [((block >> (21*k)) & mask).astype(np.float64) for k in range(3)]
        acc = np.zeros((len(block), len(b)), dtype=np.uint64)
        for k in range(5):
            d = sum(at[h] @ bt[k-h] for h in range(3) if 0 <= k-h < 3)
            u = d.astype(np.uint64)
            shift = 21*k % 61
            acc += ((u << shift) & p) + (u >> (61-shift))
        acc = (acc & p) + (acc >> 61)
        acc -= (acc >= p).astype(np.uint64)*np.uint64(p)
        for h, row in enumerate(acc):
            row = row[i+h:] if tri else row
            out[pos:pos+len(row)] = row
            pos += len(row)
    assert pos == len(out)

@cache
def code(v):
    return "(" + "".join(sorted(code(c) for c in kids[v])) + ")"

def exact_numerator(a, b):
    # Signed base-B decoding of D_28 F modulo B^379. Up to degree 378,
    # |[q^i]D_28 F| <= 2^28 binom(406,28) < B/2, by counting all
    # nonnegative color assignments, even improper ones.
    bits = 448
    B = 1 << bits
    modulus = 1 << (bits*379)
    mask = modulus-1
    weight = [0] + [sum(1 << (bits*i) for i in range(0, 379, j))
                    for j in range(1, 29)]
    @cache
    def rooted(v):
        poly = [1]
        for c in kids[v]:
            g, f = rooted(c)
            poly = convolution(poly, [f] + [-x for x in g], modulus)
        return poly, sum(x*weight[j] for j, x in enumerate(poly, 1)) & mask
    u, f = rooted(a)
    v, g = rooted(b)
    uv = convolution(u, v, modulus)
    value = (f*g - sum(x*weight[j] for j, x in enumerate(uv, 2))) & mask
    for j in range(1, 29):
        value = (value - (value << (bits*j))) & mask
    coeffs = []
    for _ in range(379):
        d = value & (B-1)
        if d >= B//2:
            d -= B
        coeffs.append(d)
        value = (value-d) >> bits
    assert sum(coeffs) == math.factorial(28)
    return coeffs

def reference(i, j):
    return (H[i][0]*H[j][0] -
            sum(x*y*w[k+h] for k, x in enumerate(H[i][1:], 1)
                for h, y in enumerate(H[j][1:], 1))) % p

with tempfile.TemporaryDirectory(prefix="ps28-", dir=".") as tmp:
    cc = shutil.which("cc") or shutil.which("clang") or shutil.which("gcc")
    join = numpy_joins
    if cc:
        libpath = Path(tmp).resolve()/"joins.so"
        proc = subprocess.run([cc, "-O3", "-std=c99", "-fPIC",
                               "-dynamiclib" if sys.platform == "darwin" else "-shared",
                               "-x", "c", "-", "-o", str(libpath)],
                              input=src, text=True, capture_output=True)
        if proc.returncode:
            print("native compile failed; using exact limb fallback:", proc.stderr[:500])
        else:
            native = ctypes.CDLL(str(libpath)).joins
            mat = np.ctypeslib.ndpointer(dtype=np.uint64, ndim=2, flags="C_CONTIGUOUS")
            vec = np.ctypeslib.ndpointer(dtype=np.uint64, ndim=1, flags="C_CONTIGUOUS")
            native.argtypes = [mat, ctypes.c_int, mat, ctypes.c_int, ctypes.c_int, vec]
            native.restype = None
            def join(a, b, tri, out):
                native(a, len(a), b, len(b), tri, out)

    order = sorted(tasks)
    checked = tie_pairs = exact_matches = 0
    digest = hashlib.sha256()
    next_batch = first_batch
    for bi in range(first_batch, len(order)):
        if time.monotonic()-start > 235:
            break
        key = order[bi]
        N = sizes[key]
        path = Path(tmp)/"batch.u64"
        vals = (np.empty(N, dtype=np.uint64) if N <= 12_000_000 else
                np.memmap(path, dtype=np.uint64, mode="w+", shape=(N,)))
        pos = 0
        for a, b, length in tasks[key]:
            dest = vals[pos:pos+length]
            join(W[a], P[b], a == b, dest)
            assert int(dest[0]) == reference(groups[a][0], groups[b][0])
            assert int(dest[-1]) == reference(groups[a][-1], groups[b][-1])
            pos += length
        del dest
        assert pos == N
        vals.sort()
        digest.update(bytes(key))
        digest.update(N.to_bytes(8, "little"))
        digest.update(memoryview(vals.astype("<u8", copy=False)).cast("B"))
        ties = set()
        for i in range(1, N, 1_000_000):
            end = min(i+1_000_000, N)
            u = vals[i:end]
            ties.update(map(int, u[u == vals[i-1:end-1]]))
            del u
        del vals
        if path.exists():
            path.unlink()
        if ties:
            hits = defaultdict(list)
            for a, b, length in tasks[key]:
                out = np.empty(length, dtype=np.uint64)
                join(W[a], P[b], a == b, out)
                n = len(groups[b])
                if a == b:
                    stops = [i*n-i*(i-1)//2 for i in range(n+1)]
                for t in ties:
                    for idx in np.flatnonzero(out == t):
                        k = int(idx)
                        if a == b:
                            i = bisect_right(stops, k)-1
                            j = i+k-stops[i]
                        else:
                            i, j = divmod(k, n)
                        hits[t].append((groups[a][i], groups[b][j]))
                del out
            for t, pairs in hits.items():
                assert len(pairs) >= 2
                actual = [(tuple(sorted((code(i), code(j)))), exact_numerator(i, j))
                          for i, j in pairs]
                for (ca, na), (cb, nb) in it.combinations(actual, 2):
                    assert ca != cb
                    tie_pairs += 1
                    if na == nb:
                        exact_matches += 1
                        print("COUNTEREXAMPLE: join the roots of each bracket-code pair:",
                              ca, cb, "common D_28 F, ascending coefficients:", na, flush=True)
                    else:
                        k = next(k for k in range(379) if na[k] != nb[k])
                        print("rejected tie:", key, t, ca, cb,
                              "numerator coefficient", k, na[k], nb[k], flush=True)
        checked += N
        next_batch = bi+1
        if next_batch % 25 == 0:
            print("balanced batches completed:", next_batch, "trees:", checked, flush=True)
    print("BALANCED RESULT: batch interval", (first_batch, next_batch),
          "of", len(order), "trees screened", checked, "modular tie pairs", tie_pairs,
          "exact matches", exact_matches, "sorted-batch SHA256", digest.hexdigest(),
          "seconds", round(time.monotonic()-start, 2), flush=True)
```
