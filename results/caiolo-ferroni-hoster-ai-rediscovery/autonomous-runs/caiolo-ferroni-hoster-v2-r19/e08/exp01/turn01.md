```python
from functools import cache
from fractions import Fraction
from math import comb
from collections import Counter
import sympy as sp

# A restriction of the one-line model retains a points on the marked
# line and b outside it. The uniform control is a=0.
def rank(a, b):
    return min(3, min(2, a) + b)

def cyclic(a, b):
    r = rank(a, b)
    return (not a or rank(a-1, b) == r) and (not b or rank(a, b-1) == r)

@cache
def H(a, b):
    r = rank(a, b)
    if a and rank(a-1, b) < r:
        return H(a-1, b)  # a primal coloop is a dual loop
    if b and rank(a, b-1) < r:
        return H(a, b-1)
    k = a+b-r
    if k == 0:
        return (1,)
    p = [0]*k + [(-1)**k]  # R_k
    buckets = {}
    for u in range(a+1):
        for v in range(b+1):
            if (u == a and v == b) or not cyclic(u, v):
                continue
            j = k - (u+v-rank(u, v))
            assert j > 0
            h = H(u, v)
            w = comb(a, u)*comb(b, v)
            row = buckets.setdefault(j, [0]*len(h))
            for i, c in enumerate(h):
                row[i] += w*c
    for j, row in buckets.items():
        w = -(-1)**j
        for i, c in enumerate(row):
            for t in range(i, i+j+1):
                p[t] += w*c
    assert p.pop() == 0 and p == p[::-1]
    return tuple(p)

@cache
def gamma(a, b):
    rem = list(H(a, b))
    D = len(rem)-1
    g = []
    for i in range(D//2+1):
        c = rem[i]
        g.append(c)
        for t in range(D-2*i+1):
            rem[t+i] -= c*comb(D-2*i, t)
    assert not any(rem)
    return tuple(g)

def profile(n, hist):
    U = gamma(0, n)
    g = list(U)
    for l, h in hist.items():
        if l >= 3 and h:
            V = gamma(l, n-l)
            for i in range(len(g)):
                g[i] += h*(V[i]-U[i])
    return tuple(g)

def grid(n):
    return sorted({Fraction(j, 16)*Fraction(2)**e
                   for e in range(-n-3, n+2) for j in range(16, 32)})

def evalneg(p, t):
    a, b = -t.numerator, t.denominator
    v, B = p[-1], 1
    for c in reversed(p[:-1]):
        B *= b
        v = a*v + B*c
    return v

def masks(p, ts):
    pos = neg = 0
    for j, t in enumerate(ts):
        v = evalneg(p, t)
        if v > 0:
            pos |= 1 << j
        elif v < 0:
            neg |= 1 << j
    return pos, neg

def cuts(d, pos, neg, ts):
    out, start = [], 0
    for i in range(1, d):
        bits = (neg if i % 2 else pos) >> start
        if not bits:
            return None
        j = start + (bits & -bits).bit_length()-1
        out.append(ts[j])
        start = j+1
    return out

def sturm(p):
    z = sp.Symbol("z")
    f = sp.Poly.from_list(list(reversed(p)), z, domain=sp.ZZ).sqf_part()
    return f.degree(), int(f.count_roots(-sp.oo, 0))

def actual(n, hist, ts):
    g = profile(n, hist)
    d = len(g)-1
    cs = cuts(d, *masks(g, ts), ts) if min(g[0], g[-1]) > 0 else None
    if cs is None:
        deg, nr = sturm(g)
        print("ACTUAL STURM", n, dict(hist), g, "square-free degree, negative roots", deg, nr)
        assert deg == nr, "candidate: reconstruct using the printed family parameters"
    return g, cs

print("Pair-budget simplex: largest initial range 3..L with common cuts;"
      " first missed vertex and its constant after scaling by choose(l,2).")
NMAX = 31
for n in range(5, NMAX+1):
    ts = grid(n)
    U = gamma(0, n)
    assert gamma(2, n-2) == U
    d = len(U)-1
    pos, neg = masks(U, ts)
    assert cuts(d, pos, neg, ts) is not None
    last, miss = 2, None
    for l in range(3, n):
        s, B = comb(l, 2), comb(n, 2)
        W = tuple(s*u+B*(v-u) for u, v in zip(U, gamma(l, n-l)))
        if min(W[0], W[-1]) <= 0:
            miss = (l, W[0], "endpoint")
            break
        pp, nn = masks(W, ts)
        if cuts(d, pos & pp, neg & nn, ts) is None:
            miss = (l, W[0], "grid")
            break
        pos, neg, last = pos & pp, neg & nn, l
    print(n, last, miss)

print("PG(2,q) with t points deleted from a fixed line:"
      " full plane and every 0<=t<=q+1 tested separately.")
for q in (2, 3, 4, 5):
    for t in range(q+2):
        n = q*q+q+1-t
        hist = Counter()
        hist[q+1] += q*(q+1-t)
        hist[q] += q*t
        hist[q+1-t] += 1
        hist = {l:h for l,h in hist.items() if l >= 3 and h}
        print("PG parameters", q, t, flush=True) if t == 0 else None
        g, cs = actual(n, hist, grid(n))
        if t == 0 and q <= 3:
            print("full plane gamma", g, "cuts", [str(-v) for v in cs])
    print("passed", q+2, "collinear-deletion profiles for q =", q)

# A line of n-2 leaves just two outside points: at most one other
# long line is possible, a triple through both. A line of n-1 is unique.
cnt = 0
for n in range(6, NMAX+1):
    ts = grid(n)
    for l, extra in ((n-1, 0), (n-2, 0), (n-2, 1)):
        hist = Counter([l])
        hist[3] += extra
        actual(n, hist, ts)
        cnt += 1
print("passed extremal realizable line profiles:", cnt)
```
