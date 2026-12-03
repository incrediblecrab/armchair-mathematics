```python
from math import comb
from itertools import product
from functools import lru_cache
import numpy as np
from sympy import primerange

def zero_words(coeff, p):
    return [w for w in product((0, 1), repeat=len(coeff))
            if sum(c*b for c, b in zip(coeff, w)) % p == 0]

print("stride 2063:", zero_words((1, -4, 6, -4, 1), 2063))
print("stride 4127:", zero_words((1, -2, 1), 4127), flush=True)

def representatives(n):
    parent = list(range(n + 1))
    def root(i):
        while parent[i] != i:
            parent[i] = parent[parent[i]]
            i = parent[i]
        return i
    for order, stride in ((8252, 2063), (8254, 4127)):
        for s in range(n - order + 1):
            for i in range(s + stride, s + order + 1, stride):
                a, b = root(s), root(i)
                parent[max(a, b)] = min(a, b)
    return [root(i) for i in range(n + 1)]

def subset_rows(cols):
    A = np.zeros((1 << len(cols), 4), dtype=np.int32)
    for j, c in enumerate(cols):
        h = 1 << j
        A[h:2*h] = A[:h] + c
    return A

def pack(A, p):
    z = A[:, 0].astype(np.int64)
    for j in (1, 2, 3):
        z = z*p + A[:, j]
    return z

def spread(x, indices):
    z = 0
    while x:
        b = x & -x
        z |= 1 << indices[b.bit_length() - 1]
        x ^= b
    return z

def join(n, p, rep, known, states):
    m = n - 3
    a, r = divmod(m, p)
    assert a in (1, 2) and r + 3 < p
    col = {}
    for j in range(a + 1):
        for i in range(r + 1):
            c = (-1)**(j+i) * comb(a, j) * comb(r, i)
            for s in range(4):
                k = rep[j*p + i + s]
                v = col.setdefault(k, [0]*4)
                v[s] = (v[s] + c) % p

    new = sorted(col.keys() - known)
    h = len(new)//2
    left, right = new[:h], new[h:]
    L = subset_rows([col[k] for k in left]) % p
    R = subset_rows([col[k] for k in right]) % p
    lk = pack(L, p)
    perm = np.argsort(lk, kind="stable")
    lk = lk[perm]
    old = [(1 << k, col[k]) for k in col.keys() & known]

    @lru_cache(maxsize=256)
    def extensions(target):
        need = pack((np.array(target, dtype=np.int32) - R) % p, p)
        lo = np.searchsorted(lk, need)
        hi = np.searchsorted(lk, need, side="right")
        out = []
        for b in np.flatnonzero(lo < hi).tolist():
            rb = spread(b, right)
            for u in perm[lo[b]:hi[b]].tolist():
                out.append(rb | spread(u, left))
        return out

    ans = []
    for z in states:
        v = [0]*4
        for bit, c in old:
            if z & bit:
                for s in range(4):
                    v[s] -= c[s]
        for extra in extensions(tuple(x % p for x in v)):
            ans.append(z | extra)
    extensions.cache_clear()
    return known.union(new), ans, len(new)

def word(z, rep, start, stop):
    return sum(((z >> rep[k]) & 1) << (k-start) for k in range(start, stop))

for n in range(8252, 8256):
    rep = representatives(n)
    known, states = {rep[0]}, [0]
    for p in reversed(list(primerange(8147, n-2))):
        known, states, exposed = join(n, p, rep, known, states)
        print("ends", n, p, "new bits", exposed, "matches", len(states), flush=True)
    e = n - 8147 + 1
    ends = lambda z: (hex(word(z, rep, 0, e)), hex(word(z, rep, 8147, n+1)))
    print("surviving ends (low bit at 0 and 8147):", n, [ends(z) for z in states])
    known, states, exposed = join(n, 4111, rep, known, states)
    end_c = n - 4111 + 1
    assert exposed == 30
    print("4111", n, "free central bits", exposed, "matches", len(states),
          "(left, right, central; central low bit at 4111):",
          [(ends(z), hex(word(z, rep, 4111, end_c))) for z in states], flush=True)
```
