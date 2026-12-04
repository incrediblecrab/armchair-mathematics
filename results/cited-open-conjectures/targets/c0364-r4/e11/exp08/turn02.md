```python
from collections import Counter
from functools import lru_cache
from math import prod
import numpy as np

with np.load("/tmp/ktt_fathook_44o8zqsc.npz", allow_pickle=False) as data:
    specs = [tuple(map(int, row)) for row in data["specs"]]
    pairs = data["pairs"].tolist()
    base = data["labels"].tolist()

def bounds(spec):
    a, u, p, v, q = spec
    F = [u]*p + [v]*q + [0]*(6-p-q)
    lo = [max(F[i], a + F[i+4] if i < 2 else 0) for i in range(6)]
    hi = [min(F[i]+a, F[i-2] if i >= 2 else F[i]+a) for i in range(6)]
    return sum(F)+2*a, lo, hi

boxes = list(map(bounds, specs))

@lru_cache(maxsize=96)
def small_grid(shape):
    return np.indices(shape, dtype=np.int16).reshape(len(shape), -1)

def product_ok(E, spec, m):
    # E already satisfies dominance, E >= F, and E[i+2] <= F[i].
    # Thus all Pieri intervals are nonempty. Only indices 0,p,p+q
    # can have nonzero length, since F has just two positive runs.
    _, u, p, v, q = spec
    u, v, h = m*u, m*v, p+q
    d0 = E[0] - np.maximum(u, E[1])
    dp = np.minimum(E[p], u) - np.maximum(v, E[p+1])
    dh = np.minimum(E[h], v) - (E[h+1] if h < 5 else 0)
    total = d0 + dp + dh
    return ((d0 >= 0) & (dp >= 0) & (dh >= 0) & ((total % 2) == 0) &
            (2*np.maximum(np.maximum(d0, dp), dh) <= total))

def parameters(i, j):
    S, lo1, hi1 = boxes[i]
    T, lo2, hi2 = boxes[j]
    L, rem = divmod(S+T, 6)
    assert rem == 0
    lo = tuple(max(x, L-y) for x,y in zip(lo1, hi2[::-1]))
    hi = tuple(min(x, L-y) for x,y in zip(hi1, lo2[::-1]))
    widths = tuple(y-x for x,y in zip(lo,hi))
    assert min(widths) >= 0
    pivot = max(range(6), key=widths.__getitem__)
    vary = tuple(k for k in range(6) if k != pivot and widths[k])
    return S, L, lo, hi, widths, pivot, vary

def enumerate_labels(i, j, par, m, listing=False):
    S, L, lo, hi, widths, pivot, vary = par
    shape = tuple(m*widths[k]+1 for k in vary)
    N = prod(shape)
    count, labels = 0, []
    for start in range(0, N, 65536):
        n = min(65536, N-start)
        E = np.empty((6,n), dtype=np.int16)
        E[:] = np.array(lo, dtype=np.int16)[:,None] * m
        if vary:
            if N <= 8192:
                G = small_grid(shape)
                for k, row in zip(vary, G):
                    E[k] += row
            else:
                ids = np.arange(start, start+n, dtype=np.int64)
                for k, radix in zip(reversed(vary), reversed(shape)):
                    E[k] += (ids % radix).astype(np.int16)
                    ids //= radix
        E[pivot] = 0
        E[pivot] = m*S - E.sum(axis=0, dtype=np.int32)
        good = ((E[pivot] >= m*lo[pivot]) & (E[pivot] <= m*hi[pivot]) &
                (E[:-1] >= E[1:]).all(axis=0))
        E = E[:, good]
        good = product_ok(E, specs[i], m) & product_ok(m*L-E[::-1], specs[j], m)
        count += int(np.count_nonzero(good))
        if listing:
            labels.extend(map(tuple, E[:, good].T.tolist()))
    return sorted(labels) if listing else count

stats, ordered, examples = Counter(), Counter(), {}
max_bound = 0
for (i,j), saved in zip(pairs, base, strict=True):
    par = parameters(i,j)
    bound = len(par[-1])
    max_bound = max(max_bound, bound)
    A, B, C = labels = enumerate_labels(i,j,par,1,True)
    assert labels == sorted(map(tuple,saved))
    x, y = [b-a for a,b in zip(A,B)], [c-a for a,c in zip(A,C)]
    k = next(k for k in range(6) if x[k])
    geom = "collinear" if all(x[k]*v == y[k]*u for u,v in zip(x,y)) else "noncollinear"
    H = (1, 3) + tuple(enumerate_labels(i,j,par,m) for m in (2,3,4))
    # Stretching is polynomial. The sum constraint eliminates the pivot,
    # leaving O(m**bound) candidate labels, each of multiplicity one.
    assert bound <= 4
    if H == (1,3,5,7,9):
        law = "linear"
    elif H == (1,3,6,10,15):
        law = "triangular"
    else:
        print("Exceptional parameters:", specs[i], specs[j], "L =", par[1],
              "base labels =", labels, "H(0..4) =", H, flush=True)
        for m in range(2,9):
            c = enumerate_labels(i,j,par,m)
            if c not in (2*m+1, (m+1)*(m+2)//2):
                print("Discrepant scale:", m, "coefficient:", c,
                      "all labels:", enumerate_labels(i,j,par,m,True), flush=True)
                break
        break
    stats[geom,law,H] += 1
    ordered[law] += 1 + (i != j)
    if law not in examples or bound > examples[law][0]:
        examples[law] = (bound, specs[i], specs[j], par[1], labels,
                         enumerate_labels(i,j,par,2,True))
else:
    print("All base label lists independently regenerated:", len(pairs))
    print("Maximum label-count polynomial degree bound:", max_bound)
    print("Unordered channel pairs by geometry, law and H(0..4):", dict(stats))
    print("Ordered channel pairs by law:", dict(ordered))
    print("Examples (bound, spec1, spec2, L, base labels, doubled labels):", examples)
```
