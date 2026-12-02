```python
from bisect import bisect_left
from fractions import Fraction
from functools import cache
from itertools import combinations
from math import isqrt
import numpy as np

P, Q = 10000019, 3
assert all(P % d for d in range(2, isqrt(P) + 1))
p = [0] + [pow(1 - pow(Q, j, P), -1, P) for j in range(1, 43)]

# A rooted type is the sorted multiset of its children's type IDs.
# Removing its largest child gives a unique smaller rooted type.
by = [[] for _ in range(15)]
by[1] = [0]
children, split = [()], [None]
for n in range(2, 15):
    for k in range(1, n):
        for base in by[n-k]:
            ch = children[base]
            start = bisect_left(by[k], ch[-1]) if ch else 0
            for v in by[k][start:]:
                by[n].append(len(children))
                children.append(ch + (v,))
                split.append((base, v))
assert list(map(len, by[1:])) == [
    1, 1, 2, 4, 9, 20, 48, 115, 286, 719, 1842, 4766, 12486, 32973
]

def mul(f, g, mod=None):
    out = [0] * (len(f) + len(g) - 1)
    for i, x in enumerate(f):
        if x:
            for j, y in enumerate(g):
                out[i+j] += x*y
    return out if mod is None else [x % mod for x in out]

def L(f, weights):
    return sum(x*y for x, y in zip(f, weights, strict=False))

msg, total = [[0, 1]], [p[1]]
for base, v in split[1:]:
    f = mul(msg[base], [total[v]] + [-x for x in msg[v][1:]], P)
    msg.append(f)
    total.append(L(f, p) % P)

def chain(blocks, weights, mod=None):
    g = blocks[0]
    for f in blocks[1:]:
        g = mul(f, [L(g, weights)] + [-x for x in g[1:]], mod)
    s = L(g, weights)
    return s if mod is None else s % mod

def prodmod(x):
    acc = 1
    while len(x) > 1:
        n = len(x) // 2 * 2
        if n < len(x):
            acc = acc * int(x[-1]) % P
        x = (x[:n:2] * x[1:n:2]) % P
    return acc * (int(x[0]) if len(x) else 1) % P

@cache
def code(t):
    return "(" + "".join(sorted(code(v) for v in children[t])) + ")"

ties = []
for m in range(4, 8):
    A = np.array([msg[t][1:] for t in by[m]], dtype=np.int64)
    C = np.array([msg[t][1:] for t in by[2*m]], dtype=np.int64)
    H = np.array([[(p[i]*p[j] - p[i+j]) % P for j in range(1, 2*m+1)]
                  for i in range(1, m+1)], dtype=np.int64)
    AH = (A @ H) % P
    KC = (AH @ C.T) % P
    # All int64 dot products have <=14 terms of magnitude <P^2.
    product, nties, checked = 1, 0, 0
    for i, j in combinations(range(len(A)), 2):
        ab = np.r_[np.int64(0), np.convolve(A[i], A[j]) % P]
        ka, kb = int(AH[i] @ ab) % P, int(AH[j] @ ab) % P
        det = (KC[i]*kb - KC[j]*ka) % P
        if i == 0:
            a, b = msg[by[m][i]], msg[by[m][j]]
            for h in {0, len(C)//2, len(C)-1}:
                c = msg[by[2*m][h]]
                actual = (chain([a,b,a,c,b], p, P) - chain([b,a,b,c,a], p, P)) % P
                assert actual == int(det[h]), (m, i, j, h, actual, det[h])
                checked += 1
        hits = np.flatnonzero(det == 0)
        nties += len(hits)
        for h in hits:
            ties.append((m, by[m][i], by[m][j], by[2*m][int(h)]))
        product = product * prodmod(det[det != 0] if len(hits) else det) % P
    print("m,AB-pairs,C-types,comparisons,modular-ties,product-nonzero-det^2,direct-checks:",
          m, len(A)*(len(A)-1)//2, len(C), len(A)*(len(A)-1)//2*len(C),
          nties, pow(product, 2, P), checked, flush=True)

# Exact rational evaluation of both assembled trees for every modular tie.
half = [0] + [Fraction(2**j, 2**j-1) for j in range(1, 43)]
@cache
def exact(t):
    if t == 0:
        return [0, 1]
    u, v = split[t]
    g = exact(v)
    return mul(exact(u), [L(g, half)] + [-x for x in g[1:]])

survivors = []
for m, i, j, h in ties:
    a, b, c = map(exact, (i, j, h))
    diff = chain([a,b,a,c,b], half) - chain([b,a,b,c,a], half)
    print("q=1/2 tie retest: m,A,B,C,exact difference:",
          m, code(i), code(j), code(h), diff, flush=True)
    if not diff:
        survivors.append((m, code(i), code(j), code(h)))
print("Survivors requiring cleared-polynomial and unrooted-code checks:", survivors)
```
