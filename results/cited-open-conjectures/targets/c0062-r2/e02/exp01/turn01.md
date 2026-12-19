```python
from functools import cache
from collections import Counter
from math import factorial, prod, comb
from time import monotonic
import numpy as np

@cache
def parts(n, cap):
    if n == 0:
        return ((),)
    return tuple((r,) + p for r in range(1, min(n, cap) + 1)
                 for p in parts(n-r, r))

@cache
def chi(lam, rho):
    if not rho:
        return int(not lam)
    m = len(lam)
    beta = [v+m-1-i for i, v in enumerate(lam)]
    result = 0
    for i, x in enumerate(beta):
        y = x-rho[0]
        if y < 0 or y in beta:
            continue
        moved = sorted(beta[:i] + beta[i+1:] + [y], reverse=True)
        nu = tuple(v for j, b in enumerate(moved) if (v := b-m+1+j))
        height = sum(y < b < x for b in beta)
        result += (-1)**height * chi(nu, rho[1:])
    return result

def polymul(a, b):
    c = [0]*(len(a)+len(b)-1)
    for j, v in enumerate(b):
        if v:
            for i, u in enumerate(a):
                c[i+j] += u*v
    return c

def gram(p, X, k):
    # k=0 uses the INVERSE Hall-Littlewood Gram matrix in the Schur basis.
    n = sum(p[0])
    f = factorial(n)
    weights, scales = [], []
    for rho in p:
        w = [1]
        for r in rho:
            if k:
                b = [int(i % r == 0) for i in range((k-1)*r+1)]
            else:
                b = [1]+[0]*(r-1)+[-1]
            w = polymul(w, b)
        weights.append(w)
        scales.append(f // prod(r**m * factorial(m) for r, m in Counter(rho).items()))
    M = max(map(len, weights))
    out = []
    for d in range(M):
        w = [a[d] if d < len(a) else 0 for a in weights]
        # Character orthogonality and Cauchy-Schwarz bound absolute dot sums.
        assert f * max(map(abs, w)) < 2**63
        u = np.array([s*v for s, v in zip(scales, w)], dtype=np.int64)
        g = (X*u) @ X.T
        assert not np.any(g % f)
        out.append(np.ascontiguousarray(g // f))
    assert np.array_equal(out[0], np.eye(len(p), dtype=np.int64))
    return out

limit = 2**63-1

def height(a):
    return max(int(a.max()), -int(a.min()))

def colnorm(a):
    return int(np.abs(a.astype(object)).sum(axis=0).max())

def narrow(a):
    return a.astype(np.int64) if a.dtype == object and height(a) <= limit else a

def conv(a, b, heights, norms, d, first=0):
    terms = [(i, d-i) for i in range(max(0, d-len(b)+1), min(len(a)-1, d-first)+1)
             if heights[i] and norms[d-i]]
    z = np.zeros_like(a[0])
    if not terms:
        return z
    bound = sum(heights[i]*norms[j] for i, j in terms)
    if all(a[i].dtype != object and b[j].dtype != object for i, j in terms):
        if bound <= limit:
            for i, j in terms:
                z += a[i] @ b[j]
            return z
        # Exact signed-limb products when a single int64 accumulator is unsafe.
        bits = min(60, 62-sum(norms[j] for i, j in terms).bit_length())
        if bits >= 1:
            result = None
            for shift in reversed(range(0, 64, bits)):
                z = np.zeros_like(z)
                for i, j in terms:
                    limb = a[i] >> shift
                    if shift+bits < 64:
                        limb = limb & ((1 << bits)-1)
                    z += limb @ b[j]
                result = (z.astype(object) if result is None
                          else result*(1 << bits) + z)
            return narrow(result)
    return narrow(sum((a[i].astype(object) @ b[j].astype(object) for i, j in terms),
                      z.astype(object)))

def factor_rows(g, diagonal, upper):
    # For Macdonald compute A=diag(H)*L_k^{-1} by requiring A*G upper triangular.
    # For HL compute K^T=L_H^T by requiring K^T*G_H^{-1} lower triangular.
    N = len(diagonal)
    D = max(map(len, diagonal))-1
    if upper:
        D = max(D, hl_degree)
    a = [np.eye(N, dtype=np.int64)]
    heights = [1]
    norms = list(map(colnorm, g))
    tri = (lambda x: np.triu(x, 1)) if upper else (lambda x: np.tril(x, -1))
    for d in range(1, D+len(g)):
        s = conv(a, g, heights, norms, d, first=1)
        if s.dtype != object and int(s.min()) == -2**63:
            s = s.astype(object)
        row = tri(-s)
        if d > D:
            assert not np.any(row), ("nonzero polynomial tail", d)
            continue
        np.fill_diagonal(row, [v[d] if d < len(v) else 0 for v in diagonal])
        a.append(narrow(row))
        heights.append(height(a[-1]))
    return a

def hookpoly(lam, k):
    h = [1]
    for i, r in enumerate(lam):
        for j in range(1, r+1):
            leg = sum(v >= j for v in lam[i+1:])
            h = polymul(h, [1]*(k*(r-j)+leg+1))
    return h

start = monotonic()
totals = Counter()
print("n k dominated-pairs scanned-degrees positive zero negative internal-zeros "
      "zero-polys nonmonic-tops maximum", flush=True)
for n in range(13):
    p = sorted(parts(n, n))
    N = len(p)
    X = np.array([[chi(lam, rho) for rho in p] for lam in p], dtype=np.int64)
    prefix = [tuple(sum(lam[:i]) for i in range(1, n+1)) for lam in p]
    dom = np.array([[all(x >= y for x, y in zip(l, m)) for m in prefix] for l in prefix])
    legs = np.array([sum(i*v for i, v in enumerate(lam)) for lam in p])
    arms = np.array([sum(comb(v, 2) for v in lam) for lam in p])
    hl_degree = comb(n, 2)
    K = [np.ascontiguousarray(a.T) for a in
         factor_rows(gram(p, X, 0), [[1] for _ in p], upper=True)]
    for d, a in enumerate(K):
        assert not np.any(a[(~dom) | (d > legs[None, :]-legs[:, None])])
    norms = list(map(colnorm, K))
    for k in (2, 3):
        H = [hookpoly(lam, k) for lam in p]
        A = factor_rows(gram(p, X, k), H, upper=False)
        B = k*arms[:, None] + legs[None, :]
        heights = list(map(height, A))
        first = np.full((N,N), -1)
        last = first.copy()
        nz = np.zeros_like(first)
        top = np.zeros((N,N), dtype=object)
        scanned = positive = negative = 0
        maximum = 0
        witness = None
        sample = []
        for d in range(len(A)+len(K)-1):
            c = conv(A, K, heights, norms, d)
            mask = dom & (d <= B)
            assert not np.any(c[~mask]), ("outside dominance/degree bound", n, k, d)
            scanned += int(mask.sum())
            positive += int((c > 0).sum())
            negative += int((c < 0).sum())
            hit = c != 0
            first[hit & (first < 0)] = d
            last[hit] = d
            top[hit] = c[hit]
            nz += hit
            if int(c.max()) > maximum:
                maximum = int(c.max())
                i, j = np.unravel_index(c.argmax(), c.shape)
                peak = (p[i], p[j], d, maximum)
            for i, j in zip(*np.where(c < 0)):
                w = (p[i], p[j], k, d, int(c[i,j]))
                if witness is None or w < witness:
                    witness = w
            if n == 12:
                sample.append(int(c[p.index((5,4,2,1)), p.index((3,3,2,2,1,1))]))
        holes = int((last-first+1-nz)[nz > 0].sum())
        null = int((dom & (nz == 0)).sum())
        nonmonic = int(((top != 1) & (nz > 0)).sum())
        stats = dict(pairs=int(dom.sum()), scanned=scanned, positive=positive,
                     zero=scanned-positive-negative, negative=negative, holes=holes,
                     zero_polys=null, nonmonic=nonmonic)
        if n:
            totals.update(stats)
        print(n, k, *stats.values(), maximum, flush=True)
        if witness:
            print("FIRST NEGATIVE:", witness, flush=True)
            raise SystemExit
        if n == 12:
            s = [(d, v) for d, v in enumerate(sample) if v]
            print("size-12 peak:", peak, "sample (5,4,2,1)->(3,3,2,2,1,1):",
                  s[:3], "degree 40:", sample[40], s[-3:], flush=True)
print("TOTAL sizes 1..12:", dict(totals), "seconds:", round(monotonic()-start, 2))
```
