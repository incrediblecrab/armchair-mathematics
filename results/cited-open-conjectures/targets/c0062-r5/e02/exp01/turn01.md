```python
from collections import Counter
from functools import cache
from time import monotonic
import numpy as np

N = 16
KS = (2, 3, 4)
LIMIT = (1 << 63) - 1
start = monotonic()

@cache
def parts(n, cap):
    if n == 0:
        return ((),)
    return tuple((i,) + a for i in range(1, min(n, cap) + 1)
                 for a in parts(n-i, i))

P = [parts(n, n) for n in range(N+1)]
idx = [{a: i for i, a in enumerate(ps)} for ps in P]

@cache
def dom(a, b):
    s = 0
    for i, x in enumerate(b):
        s += (a[i] if i < len(a) else 0) - x
        if s < 0:
            return False
    return True

def pmul(a, b):
    c = [0] * (len(a)+len(b)-1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            c[i+j] += x*y
    return tuple(c)

@cache
def gaussian(n, r):
    assert 0 <= r <= n
    if r == 0 or r == n:
        return (1,)
    x, y = gaussian(n-1, r), gaussian(n-1, r-1)
    shift = n-r
    out = list(x) + [0]*(shift+len(y)-len(x))
    for j, v in enumerate(y):
        out[shift+j] += v
    return tuple(out)

@cache
def vertical(a, r):
    groups = tuple(Counter(a).items())
    out = []
    def visit(i, left, prefix):
        if i == len(groups):
            b = prefix + (1,)*left
            changed = Counter(v for j, v in enumerate(b)
                              if j >= len(a) or v != a[j])
            w = (1,)
            for v, count in changed.items():
                w = pmul(w, gaussian(b.count(v), count))
            out.append((b, w))
            return
        v, m = groups[i]
        for h in range(min(m, left)+1):
            visit(i+1, left-h, prefix+(v+1,)*h+(v,)*(m-h))
    visit(0, r, ())
    return tuple(out)

@cache
def cells(a):
    return {(i, j): (v-j-1, sum(u > j for u in a[i+1:]))
            for i, v in enumerate(a) for j in range(v)}

@cache
def hook(a, k):
    return Counter(k*x+y+1 for x, y in cells(a).values())

def ratio(lam, a, nu, k):
    # D_lam / D_nu times the Macdonald vertical Pieri coefficient.
    sig = hook(lam, k).copy()
    sig.subtract(hook(nu, k))
    changed = {i for i, v in enumerate(nu) if i >= len(a) or a[i] != v}
    cols = {nu[i]-1 for i in changed}
    for (i, j), (x, y) in cells(a).items():
        if j in cols and i not in changed:
            X, Y = cells(nu)[i, j]
            sig[k*X+Y+1] += 1
            sig[k*(X+1)+Y] -= 1
            sig[k*x+y+1] -= 1
            sig[k*(x+1)+y] += 1
    return sig

# Matrices have degree on axis 0 and target on axis 1. Each carries
# an upper bound on the absolute values of its entries for safe int64 use.
def magnitude(a):
    return max(int(a.max()), -int(a.min()))

def guard(a, b, factor):
    if a.dtype != object and b*factor > LIMIT:
        b = magnitude(a)
        if b*factor > LIMIT:
            a = a.astype(object)
    return a, b

def times_factors(term, sig):
    a, b = term
    for e, h in sorted(sig.items()):
        assert h >= 0
        for _ in range(h):
            a, b = guard(a, b, 2)
            v = np.zeros((len(a)+e, a.shape[1]), dtype=a.dtype)
            v[:len(a)] = a
            v[e:] -= a
            a, b = v, 2*b
    return a, b

def subtract(term, other):
    a, b = term
    c, d = other
    if b+d > LIMIT:
        b, d = magnitude(a), magnitude(c)
    dtype = object if a.dtype == object or c.dtype == object or b+d > LIMIT else np.int64
    if len(c) > len(a) or a.dtype != dtype:
        v = np.zeros((max(len(a),len(c)), a.shape[1]), dtype=dtype)
        v[:len(a)] = a
        a = v
    a[:len(c), :c.shape[1]] -= c
    return a, b+d

def exact_divide(term, den):
    a, b = term
    for e, h in sorted(den.items(), reverse=True):
        for _ in range(h):
            L, w = a.shape
            assert L > e
            blocks = (L+e-1)//e
            a, b = guard(a, b, blocks)
            v = np.zeros((blocks*e, w), dtype=a.dtype)
            v[:L] = a
            v = v.reshape(blocks, e, w)
            np.cumsum(v, axis=0, dtype=a.dtype, out=v)
            v = v.reshape(-1, w)
            assert not v[L-e:].any(), ("nonzero polynomial remainder", e)
            a, b = v[:L-e], b*blocks
    nz = np.flatnonzero(np.any(a != 0, axis=1))
    assert len(nz)
    a = a[:nz[-1]+1]
    b = magnitude(a)
    return (a.astype(np.int64) if a.dtype == object and b <= LIMIT else a.copy()), b

def hl_product(lam, alpha, r, source):
    src, bound = source
    n, m = sum(lam), sum(alpha)
    width = idx[n][lam]+1
    edges = []
    masses = [0]*width
    extra = 0
    for j, beta in enumerate(P[m][:src.shape[1]]):
        if not dom(alpha, beta):
            continue
        for mu, w in vertical(beta, r):
            i = idx[n][mu]
            assert i < width
            edges.append((j, i, w))
            extra = max(extra, len(w)-1)
            masses[i] += sum(w)
    bound *= max(masses)
    dtype = object if src.dtype == object or bound > LIMIT else np.int64
    src = src.astype(dtype, copy=False)
    v = np.zeros((len(src)+extra, width), dtype=dtype)
    for j, i, w in edges:
        for d, c in enumerate(w):
            v[d:d+len(src),i] += src[:,j] if c == 1 else c*src[:,j]
    return v, bound

def make_row(lam, k, previous, current):
    r = len(lam)
    a = tuple(x-1 for x in lam if x > 1)
    G = hook(lam, k).copy()
    G.subtract(hook(a, k))
    G[1] -= r
    strips = vertical(a, r)
    assert max(nu for nu, _ in strips) == lam
    others = [(nu, ratio(lam, a, nu, k)) for nu, _ in strips if nu != lam]
    den = Counter()
    for s in [G] + [v for _, v in others]:
        for e, h in s.items():
            den[e] = max(den[e], -h)
    def cleared(s):
        v = den.copy()
        v.update(s)
        assert all(h >= 0 for h in v.values())
        return v
    term = times_factors(hl_product(lam, a, r, previous[a]), cleared(G))
    for nu, s in others:
        term = subtract(term, times_factors(current[nu], cleared(s)))
    return exact_divide(term, den)

def run():
    keep = {k: {(): (np.ones((1,1), dtype=np.int64), 1)} for k in KS}
    fact = (1,)
    sample = ((5,4,3,2,1), (4,4,3,2,2))
    for n in range(1, N+1):
        fact = pmul(fact, (1,)*n)
        for k in KS:
            current = {}
            pairs = positive = above128 = gaps = not_monic = deg_mismatch = 0
            maxdegree = 0
            for lam in P[n]:
                row = make_row(lam, k, keep[k], current)
                current[lam] = row
                arr = row[0]
                arms = sum(x for x, y in cells(lam).values())
                col = arr[:,0]
                shift = k*arms
                assert not col[:shift].any() and tuple(col[shift:shift+len(fact)]) == fact
                assert not col[shift+len(fact):].any()
                for j, mu in enumerate(P[n][:arr.shape[1]]):
                    v = arr[:,j]
                    if not dom(lam, mu):
                        assert not v.any()
                        continue
                    pairs += 1
                    for offset, segment in ((0,v[:129]), (129,v[129:])):
                        neg = np.flatnonzero(segment < 0)
                        if len(neg):
                            d = offset + int(neg[0])
                            print("CANDIDATE", lam, mu, k, d, int(v[d]), flush=True)
                            return
                    nz = np.flatnonzero(v)
                    if len(nz):
                        lo, hi = int(nz[0]), int(nz[-1])
                        gaps += hi-lo+1-len(nz)
                        not_monic += int(v[hi] != 1)
                        deg_mismatch += int(hi != shift+sum(i*x for i,x in enumerate(mu)))
                        maxdegree = max(maxdegree, hi)
                        positive += len(nz)
                        above128 += int(np.count_nonzero(nz > 128))
                        if (lam, mu) == sample:
                            mid = (lo+hi)//2
                            print("SAMPLE k,lo,hi,first,mid,at_mid,last,sum:",
                                  k,lo,hi,int(v[lo]),mid,int(v[mid]),int(v[hi]),
                                  sum(map(int,v)),flush=True)
            keep[k].update((a, v) for a, v in current.items() if n+len(a) <= N)
            print("n k rows pairs positive above128 gaps nonmonic degMismatch maxDegree seconds:",
                  n,k,len(current),pairs,positive,above128,gaps,not_monic,
                  deg_mismatch,maxdegree,round(monotonic()-start,1),flush=True)

run()
```
