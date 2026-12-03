```python
from itertools import product
from math import comb
import numpy as np

p = 65537

def compositions(d, n):
    if n == 1:
        yield (d,)
    else:
        for i in range(d + 1):
            for tail in compositions(d - i, n - 1):
                yield (i,) + tail

def partitions(d, hi):
    if d == 0:
        yield ()
    for s in range(min(d, hi), 0, -1):
        for tail in partitions(d - s, s):
            yield (s,) + tail

def matrix_test(n):
    K = n + 1
    rows = {a: i for i, a in enumerate(compositions(K, n))}
    S = len(rows)
    assert S == comb(2*n, n-1)
    H = np.zeros((S, S+1), dtype=np.int64)
    R = h = 0
    for b in product(*(range(i+1) for i in range(n))):
        if sum(b) == K:
            h += 1
        if sum(b) >= K:
            continue
        for word in partitions(K-sum(b), n):
            v = {b: 1}
            for s in reversed(word):
                out = {}
                for a, c in v.items():
                    for i in range(n):
                        e = a[:i] + (a[i]+s,) + a[i+1:]
                        out[e] = (out.get(e, 0) + c*(1+i+n*a[i])) % p
                v = out
            for a, c in v.items():
                H[rows[a], R] = c
            R += 1
    assert R+h == S
    for i in range(n):
        a = tuple(K if j == i else 0 for j in range(n))
        H[rows[a], R] = 1+i  # P_K 1 at q=1
    H = H[:, :R+1]
    rank = 0
    det = 1
    for j in range(R+1):
        if j == R:
            before, minor = rank, det
        nz = np.flatnonzero(H[rank:, j])
        if not len(nz):
            continue
        i = rank + int(nz[0])
        H[[rank, i]] = H[[i, rank]]
        u = int(H[rank, j])
        det = det*u % p
        factors = H[rank+1:, j] * pow(u, -1, p) % p
        H[rank+1:, j:] = (H[rank+1:, j:] - factors[:, None]*H[rank, j:]) % p
        rank += 1
    print("matrix (n,S,h,R,rank_H,rank_aug,pivot_product):",
          (n,S,h,R,before,rank,minor), flush=True)

# Independently expand a candidate syzygy over Z[q], without specializing.
# Its input for P_{K-|A|} is C_A * product_{i in A} y_i.
def times_linear(f, a, b):
    g = [0]*(len(f)+1)
    for k, v in enumerate(f):
        g[k] += a*v
        g[k+1] += b*v
    return tuple(g)

def syzygy_test(n):
    K = n+1
    coeffs = {}
    for mask in range(1 << n):
        f = (1,)
        a = tuple((mask >> i) & 1 for i in range(n))
        s = K-sum(a)
        for i, bit in enumerate(a):
            f = times_linear(f, -1, -i) if bit else times_linear(f, 1, i+n)
        for i, bit in enumerate(a):
            e = a[:i] + (bit+s,) + a[i+1:]
            g = times_linear(f, 1, i+n*bit)
            if e not in coeffs:
                coeffs[e] = g
            else:
                coeffs[e] = tuple(x+y for x,y in zip(coeffs[e],g))
    bad = sum(any(f) for f in coeffs.values())
    print("integer polynomial syzygy (n,monomials,nonzero_residuals):",
          (n,len(coeffs),bad), flush=True)
    assert not bad

for n in (4,5,6):
    matrix_test(n)
for n in range(4,11):
    syzygy_test(n)
```
