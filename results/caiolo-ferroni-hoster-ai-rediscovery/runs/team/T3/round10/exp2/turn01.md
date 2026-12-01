```python
from itertools import combinations, product
from math import comb
from fractions import Fraction
import numpy as np

def mask(items):
    return sum(1 << i for i in items)

def gamma(n, m, blocks):
    N, r = n + m, 4 + m
    x = np.arange(1 << N, dtype=np.int32)
    size = np.fromiter((i.bit_count() for i in range(len(x))), dtype=np.int16)
    marks = (1 << m) - 1
    T = (x & ((1 << n) - 1)) & (~marks | (x >> n))
    forbidden = np.zeros(1 << n, dtype=np.int16)
    for B in blocks:
        forbidden[B] = 1
    rk = size - size[T] + np.minimum(size[T], 4) - forbidden[T]
    assert rk[-1] == r
    flat = np.ones(len(x), dtype=bool)
    for i in range(N):
        bit = 1 << i
        flat &= ((x & bit) != 0) | (rk[x | bit] > rk)
    layer = np.where(flat, rk, -1)

    # z[S,X] counts chains with rank set S contained in X.
    # A fixed flag count is at most r**N; all transforms here fit in int64.
    assert (1 << (r-1)) * r**N < 2**63
    z = np.empty((1 << (r-1), len(x)), dtype=np.int64)
    z[0] = 1
    f = np.empty(len(z), dtype=np.int64)
    f[0] = 1
    for i in range(1, r):
        h = 1 << (i-1)
        v = z[h:2*h]
        np.multiply(z[:h], layer == i, out=v)
        f[h:2*h] = v.sum(axis=1)
        if i < r-1:
            for k in range(N):
                s = 1 << k
                w = v.reshape(h, -1, 2*s)
                w[:, :, s:] += w[:, :, :s]

    beta = f.copy()
    for i in range(r-1):
        s = 1 << i
        w = beta.reshape(-1, 2*s)
        w[:, s:] -= w[:, :s]
    assert beta.min() >= 0
    g = [0] * ((r-1)//2 + 1)
    for S in range(1 << (r-2)):
        if not (S & (S << 1)):
            g[S.bit_count()] += int(beta[(len(f)-1) ^ S])
    spanning_sizes = size[rk == r]
    assert g[0] == (-1)**r * int(np.sum(1 - 2*(spanning_sizes % 2)))
    return tuple(g)

def disc(g):
    if len(g) == 3:
        a,b,c = g
        return b*b - 4*a*c
    a,b,c,d = g
    return b*b*c*c - 4*a*c**3 - 4*b**3*d - 27*a*a*d*d + 18*a*b*c*d

def scan(n, m):
    base = gamma(n, m, ())
    delta = []
    for j in range(m+1):
        B = mask(range(j)) | mask(range(m, m+4-j))
        one = gamma(n, m, (B,))
        delta.append(tuple(u-v for u,v in zip(one,base)))
    print("n,m", (n,m), "G0", base, "deltas j=0..m", delta, flush=True)

    def predict(bs):
        return tuple(v + sum(b*d[k] for b,d in zip(bs,delta))
                     for k,v in enumerate(base))

    if (n,m) == (8,4):
        planes = [C for C in combinations(range(8),4)
                  if C[0]^C[1]^C[2]^C[3] == 0]
        swap = {3:4, 4:3}
        pairs = [(2*i,2*i+1) for i in range(4)]
        vamos = [p+q for p,q in list(combinations(pairs,2))[:-1]]
        for name, sets in [("AG-plane", planes),
                           ("AG-nonplane", [tuple(swap.get(i,i) for i in C) for C in planes]),
                           ("Vamos", vamos)]:
            blocks = tuple(map(mask,sets))
            profile = tuple(sum((B & 15).bit_count() == j for B in blocks)
                            for j in range(5))
            actual = gamma(n,m,blocks)
            assert actual == predict(profile)
            print("direct", name, profile, actual, flush=True)

    rhs = [comb(m,i)*comb(n-m,3-i) for i in range(4)]
    caps = []
    for j in range(m+1):
        caps.append(min(([rhs[j]//(4-j)] if j < 4 else [])
                        + ([rhs[j-1]//j] if j else [])))
    count, suspects, minD, minS = 0, [], None, None
    ming = list(base)
    for bs in product(*(range(c+1) for c in caps)):
        b = bs + (0,)*(5-len(bs))
        if any((4-i)*b[i] + (i+1)*b[i+1] > rhs[i] for i in range(4)):
            continue
        count += 1
        g = predict(bs)
        D = disc(g)
        if D <= 0 or min(g) <= 0:
            suspects.append((bs,g,D))
        ming = [min(u,v) for u,v in zip(ming,g)]
        minD = min((D,bs,g),minD) if minD is not None else (D,bs,g)
        if g[0]*g[-1] != 0:
            den = (g[0]*g[-1])**(len(g)-2)
            s = (Fraction(D,den),bs,g)
            minS = min(s,minS) if minS is not None else s
    print("profiles", count, "coefficient minima", ming, "min (disc,profile,G)", minD,
          "min normalized", minS, "suspects", len(suspects), suspects[:5], flush=True)

for n,m in product((8,9),(2,3,4)):
    scan(n,m)
```
