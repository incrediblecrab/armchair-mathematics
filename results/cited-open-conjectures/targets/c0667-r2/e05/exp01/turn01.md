```python
from collections import Counter
from functools import cache, lru_cache
from itertools import chain, combinations_with_replacement, groupby, product
from math import ceil, prod
import numpy as np

def partitions(n, cap):
    if n == 0:
        yield ()
    for s in range(min(n, cap), 0, -1):
        for tail in partitions(n-s, s):
            yield (s,) + tail

def groups(part):
    return [(s, sum(1 for _ in g)) for s, g in groupby(part)]

# A rooted type is determined by the multiset of its children's rooted types.
children, by_size = [], [range(0)]
for n in range(1, 12):
    start = len(children)
    for part in partitions(n-1, n-1):
        options = [combinations_with_replacement(by_size[s], m)
                   for s, m in groups(part)]
        for blocks in product(*options):
            children.append(tuple(sorted(chain.from_iterable(blocks))))
    by_size.append(range(start, len(children)))
code = {c: i for i, c in enumerate(children)}
assert len(code) == len(children)
assert [len(r) for r in by_size[1:]] == [1,1,2,4,9,20,48,115,286,719,1842]

def edges(kids):
    out = []
    def visit(v, cs):
        for i in cs:
            w = len(out) + 1
            out.append((v, w))
            visit(w, children[i])
    visit(0, kids)
    return out

def root_children(edge, row):
    return (row[0],) + children[row[1]] if edge else row

# At x=a/d, P=det(aI-dA), Q=det(aI-dA_{-root}).
# The root pivot of xI-A is P/(dQ). All thresholds have odd numerator
# and power-of-two denominator >1, so no integral monic polynomial vanishes.
def combine(items, a, d):
    q, off, neg = 1, 0, 0
    for p_i, q_i, neg_i in items:
        off, q = off*p_i + q*q_i, q*p_i
        neg += neg_i
    p = a*q - d*d*off
    assert p != 0
    return p, q, neg + ((p < 0) != (q < 0))

@lru_cache(maxsize=65536)
def branch(i, a, d):
    return combine((branch(j,a,d) for j in children[i]), a, d)

def count(kids, a, d):
    return combine((branch(j,a,d) for j in kids), a, d)[2]

D = 1 << 48
def isolate(kids, d=D):
    bounds = []
    for rank in (1, 2):
        lo, hi = -d, 3*d
        assert count(kids, 2*lo+1, d) >= rank > count(kids, 2*hi+1, d)
        while hi-lo > 1:
            mid = (lo+hi)//2
            if count(kids, 2*mid+1, d) >= rank:
                lo = mid
            else:
                hi = mid
        bounds.append((2*lo+1, 2*hi+1))
    (l1,h1),(l2,h2) = bounds
    return l1-h2, h1-l2, bounds

halves, comet = [], []
for k in range(11):
    h = code[(0,)*k]
    for _ in range((22-2*k)//2 - 1):
        h = code[(h,)]
    assert h in by_size[11]
    halves.append(h)
    comet.append(isolate(root_children(True, (h,h))))
assert len(set(halves)) == 10
U = comet[5][1]  # The actual dyadic upper bound is U/D.
print("D =", D, "strict D-scaled comet gap intervals, k=0..10:",
      [x[:2] for x in comet])
print("C(5,12) strict D-scaled eigenvalue intervals:", comet[5][2], flush=True)

# The first proposed threshold is just above a numerical branch-radius
# estimate rounded to an eighth. It is never used to certify a sign.
def radius_bin(kids):
    e = edges(kids)
    A = np.zeros((len(e)+1, len(e)+1))
    for v,w in e:
        A[v,w] = A[w,v] = 1
    return ceil(8 * np.linalg.eigvalsh(A)[-1])
bins = np.array([radius_bin(c) for c in children], dtype=np.int16)

d0 = 8192
step = d0//512  # First seek the stronger certificate g > 1/512.
assert step*D > U*d0
S = 1 << 32

@lru_cache(maxsize=512)
def table(a):
    inv, piv, full, interior, triples = [], [], [], [], []
    for cs in children:
        p,q,n = combine((triples[j] for j in cs), a, d0)
        triples.append((p,q,n))
        inv.append((S*d0*q)//p)
        piv.append((S*p)//(d0*q))
        full.append(n)
        interior.append(n - ((p < 0) != (q < 0)))
    limit = max(max(map(abs, inv)), max(map(abs, piv)))
    typ = np.int64 if limit < 1<<56 else object
    return (np.array(inv, dtype=typ), np.array(piv, dtype=typ),
            np.array(full, dtype=np.int8), np.array(interior, dtype=np.int8))

def counts(edge, rows, a):
    inv, piv, full, interior = table(a)
    if edge:
        i,j = rows.T
        # The last pivot is pivot(j) - 1/pivot(i).
        diff = piv[j] - inv[i]
        n = full[i] + interior[j] + (diff < 0)
        ambiguous = diff == 0
    else:
        # S times the last pivot is in (diff-degree, diff].
        diff = a*(S//d0) - inv[rows].sum(axis=1)
        n = full[rows].sum(axis=1) + (diff <= 0)
        ambiguous = (0 < diff) & (diff < rows.shape[1])
    for ix in np.flatnonzero(ambiguous):
        kids = root_children(edge, tuple(map(int, rows[ix])))
        n[ix] = count(kids, a, d0)
    return n

passed, seen, witnesses = Counter(), Counter(), Counter()
late = []

def search(edge, rows, lo, hi, m=None):
    if not len(rows):
        return
    if lo > hi:
        late.extend((edge, tuple(map(int,r))) for r in rows)
        return
    if m is None:
        m = (lo+hi)//2
    a = 2*m+1
    n = counts(edge, rows, a)
    low, high, one = n >= 2, n == 0, n == 1
    if one.any():
        nn = counts(edge, rows[one], a+step)
        assert np.all(nn <= 1)
        good = int(np.count_nonzero(nn == 1))
        passed[edge] += good
        witnesses[a] += good
        high[one] = nn == 0
    if low.any():
        search(edge, rows[low], m+1, hi)
    if high.any():
        search(edge, rows[high], lo, m-1)

def screen(edge, rows):
    seen[edge] += len(rows)
    z = bins[rows].max(axis=1)
    for b in np.unique(z):
        search(edge, rows[z==b], 0, 5*d0//2-1, int(b)*(d0//16))

@cache
def choices(s, m):
    return np.array(list(combinations_with_replacement(by_size[s],m)),
                    dtype=np.int16)

# A unique centroid has only branches of order strictly less than 11.
for part in partitions(21, 10):
    opts = [choices(s,m) for s,m in groups(part)]
    size = prod(map(len,opts))
    for first in range(0, size, 32768):
        ix = np.arange(first, min(first+32768,size))
        blocks = []
        for o in opts:
            blocks.append(o[ix % len(o)])
            ix //= len(o)
        screen(False, np.concatenate(blocks, axis=1))
print("unique centroid: seen, coarse certificates, to isolate:",
      seen[False], passed[False], len(late), flush=True)
assert seen[False] == 3926353

# Every balanced comet here has a centroid edge and two identical halves.
r = by_size[11]
excluded = 0
for start in range(r.start, r.stop, 24):
    i = np.arange(start, min(start+24,r.stop), dtype=np.int32)
    left = np.repeat(i, r.stop-i)
    right = np.concatenate([np.arange(j,r.stop,dtype=np.int32) for j in i])
    skip = (left == right) & np.isin(left, halves)
    excluded += int(skip.sum())
    screen(True, np.column_stack((left[~skip],right[~skip])))
assert excluded == 10 and seen[True]+excluded == 1697403
assert sum(seen.values()) == sum(passed.values())+len(late)
print("centroid edge: seen including comets, excluded comets, coarse certificates:",
      seen[True]+excluded, excluded, passed[True])
print("coarse certificates total:", sum(passed.values()),
      "different successful thresholds:", sum(v>0 for v in witnesses.values()),
      "to isolate across both cases:", len(late), flush=True)

results = []
fine_ok = 0
for edge,row in late:
    kids = root_children(edge,row)
    L,H,ev = isolate(kids)
    t = ev[1][1]
    if L > U:
        assert count(kids,t,D) == count(kids,t+U,D) == 1
        fine_ok += 1
    results.append((L,H,edge,row,ev))
    if L <= U:
        status = ("BEATS EVERY COMET" if H < min(c[0] for c in comet)
                  else "comparison needs closer inspection")
        print(status, "gap numerators", (L,H), "edges", edges(kids))

print("fine certificates:", fine_ok, "out of", len(results))
print("noncomets certified above U/D:", sum(passed.values())+fine_ok,
      "out of", sum(seen.values()))
print("noncomets certified strictly above 1/512:",
      sum(passed.values())+sum(L>=D//512 for L,H,e,r,ev in results))
for L,H,e,r,ev in sorted(results)[:6]:
    print("isolated noncomet:", "edge centroid" if e else "unique centroid",
          "D*gap", (L,H), "D*eigenvalues", ev,
          "edges", edges(root_children(e,r)))
```
