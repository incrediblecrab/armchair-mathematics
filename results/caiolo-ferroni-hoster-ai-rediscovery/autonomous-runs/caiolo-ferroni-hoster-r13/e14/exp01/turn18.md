```python
from math import comb, factorial, gcd
from functools import cache, reduce
from fractions import Fraction
from collections import Counter
import numpy as np

# Use the same paired-flag certificate at the lower ranks, so the final
# exclusion can be reproduced with one recurrence and one binning rule.
BITS = 224
MASK = (1 << BITS) - 1

@cache
def partitions(n, least=1):
    if n == 0:
        return ((),)
    return tuple((a,) + p for a in range(least, n+1)
                 for p in partitions(n-a, a))

@cache
def options(f):
    ans = []
    for p in partitions(2+f):
        if len(p) == 1:
            continue
        c = Counter(p)
        g = reduce(gcd, c.values())
        ans.append(tuple((a, w//g) for a, w in c.items()))
    return ans

@cache
def insert_weights(a, L):
    return [factorial(a)*comb(j+a-1, a-1) for j in range(L+1)]

def child(D, T, a):
    U, V = [0]*a, [0]*a
    u = v = 0
    for j, w in enumerate(insert_weights(a, len(T)-1)):
        u += w*T[j]
        v += w*(T[j] + ((D[-1]-D[j]) << BITS))
        U.append(u)
        V.append(v)
    return U, V

def paired(r):
    R = r-1
    raw = [[] for _ in range(5)]
    def walk(k, e, D, T):
        if k == R:
            raw[e].append(T)
            return
        if k+1 == R:
            for a in range(1, 6-e):
                walk(R, e+a-1, *child(D, T, a))
            return
        for f in range(5-e):
            both = {}
            for opt in options(f):
                for a, _ in opt:
                    if a not in both:
                        if k:
                            U, V = child(D, T, a)
                        else:
                            U = V = [0]*a + [factorial(a)]
                        both[a] = child(U, V, 2+f-a)
                U, V = ([sum(w*y for (_, w), y in zip(opt, col))
                         for col in zip(*(both[a][i] for a, _ in opt))]
                        for i in (0, 1))
                walk(k+2, e+f, U, V)
    walk(0, 0, None, None)
    ans = []
    for e, rows in enumerate(raw):
        P = np.asarray(rows, dtype=object)
        F = np.stack([((P >> (BITS*i)) & MASK).astype(float)
                      for i in range(R//2+1)], axis=-1)
        ans.append((P, F))
    return ans

def propose(C):
    def roots(j):
        y = np.roots(C[j, ::-1])
        if max(abs(y.imag)) > 1e-8 or max(y.real) >= 0:
            return None
        return np.sort(-y.real)
    def rational(a, b):
        low, high = a**.65*b**.35, a**.35*b**.65
        q = 1
        while int(low*q)+1 >= high*q:
            q *= 2
        return Fraction(int(low*q)+1, q)
    rr = roots(0)
    if rr is None:
        return None
    lo, hi = rr[:-1].copy(), rr[1:].copy()
    for _ in range(120):
        if any(lo >= hi):
            return None
        pts = tuple(rational(a, b) for a, b in zip(lo, hi))
        ok = True
        for i, p in enumerate(pts, 1):
            v = np.array([(-float(p))**j for j in range(C.shape[1])])
            ev = (-1)**i*np.einsum("ij,j->i", C, v)
            if ev.min() <= 0:
                ok = False
                rr = roots(np.argmin(ev/np.einsum("ij,j->i", C, abs(v))))
                if rr is None:
                    return None
                lo = np.maximum(lo, rr[:-1])
                hi = np.minimum(hi, rr[1:])
        if ok:
            return pts
    return None

def sweep(r):
    R = r-1
    h = R//2
    G = paired(r)
    bins = []
    def test(a, b):
        W = {}
        approx = []
        for e, (P, F) in enumerate(G):
            L = R+e
            start = max(a, e+2)
            if b is None:
                rows = [[comb(start-e+j-1, j-k) if j >= k else 0
                         for j in range(L+1)] for k in range(L+1)]
            elif start <= b:
                rows = [[comb(q-e+j-1, j) for j in range(L+1)]
                        for q in range(start, b+1)]
            else:
                continue
            assert factorial(L)*6**4*max(map(sum, rows)) < 1 << BITS
            W[e] = np.asarray(rows, dtype=object)
            w = W[e].astype(float)
            w /= w.max(axis=1)[:, None]
            C = (w @ F).reshape(-1, h+1)
            approx.append(C/C.max(axis=1)[:, None])
        pts = propose(np.concatenate(approx))
        if pts is None:
            return False
        powers = np.asarray([[(-1)**i*(-p.numerator)**j*p.denominator**(h-j)
                              for i, p in enumerate(pts, 1)]
                             for j in range(h+1)], dtype=object)
        checked = 0
        for e, w in W.items():
            P = G[e][0]
            for off in range(0, len(P), 160):
                Y = (P[off:off+160] @ w.T).ravel()
                C = np.stack([(Y >> (BITS*j)) & MASK for j in range(h+1)], axis=1)
                assert C[:, 0].min() > 0 and C[:, -1].min() > 0
                assert (C @ powers).min() > 0
                checked += len(Y)
        bins.append((a, b, tuple(map(str, pts)), checked))
        return True
    def cover(a, b):
        if test(a, b):
            return
        assert a != b and a < 1000, (r, a, b)
        k = 2*a-1 if b is None else (a+b)//2
        cover(a, k)
        cover(k+1, b)
    if not test(2, None):
        for a, b in [(2, 5), (6, 11), (12, None)]:
            cover(a, b)
    print("r", r, "paired types", sum(len(P) for P, _ in G),
          "certified q bins", [(a, b) for a, b, _, _ in bins],
          "integer polynomials", sum(n for _, _, _, n in bins),
          "last-bin separators", bins[-1][2], flush=True)

for r in [*range(5, 18), 19]:
    sweep(r)
```
