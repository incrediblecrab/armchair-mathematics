```python
from collections import Counter
from functools import lru_cache
from itertools import combinations_with_replacement
from math import prod
import numpy as np

# Canonical rooted types, ordered by size. A type is its sorted tuple of child IDs.
children, sizes, bysize = [], [], {}
def forests(weight, first=0):
    if weight == 0:
        yield ()
        return
    for j in range(first, len(children)):
        if sizes[j] > weight:
            break
        for tail in forests(weight - sizes[j], j):
            yield (j,) + tail

for s in range(1, 11):
    new = list(forests(s-1))
    bysize[s] = range(len(children), len(children) + len(new))
    children.extend(new)
    sizes.extend([s]*len(new))
assert [len(r) for r in bysize.values()] == [1,1,2,4,9,20,48,115,286,719]
typeid = {ch: j for j, ch in enumerate(children)}

# At odd order the centroid is unique. For a comet it has two identical arms.
comet_arm = {}
for k in range(10):
    arm = typeid[(0,)*k]
    for _ in range((21-2*k-1)//2 - 1):
        arm = typeid[(arm,)]
    assert sizes[arm] == 10
    comet_arm[k] = arm
assert len(set(comet_arm.values())) == 9

B, S = 8192, 1 << 28
STEP = B//512

def branch_data(a):
    # P = det(aI-BA), Q = determinant after deleting the root.
    # Every pivot is nonzero: a/B is nonintegral rational, hence not an
    # eigenvalue of any integer adjacency matrix. Inertia includes multiplicity.
    P, Q, neg = [], [], []
    for ch in children:
        q = prod(P[j] for j in ch)
        p = a*q - B*B*sum(Q[j]*(q//P[j]) for j in ch)
        assert p != 0
        P.append(p)
        Q.append(q)
        neg.append(sum(neg[j] for j in ch) + (p*q < 0))
    return P, Q, neg

@lru_cache(maxsize=2048)
def table(a):
    P, Q, neg = branch_data(a)
    f = [(S*B*q)//p for p, q in zip(P, Q)]
    # At most 20 summands per row. Use Python integers if int64 is insufficient.
    dtype = np.int64 if max(map(abs, f)) < 2**62//21 else object
    return np.array(f, dtype=dtype), np.array(neg, dtype=np.int8)

exact_fallbacks = 0
def above(rows, a):
    global exact_fallbacks
    f, neg = table(a)
    low = f[rows].sum(axis=1)
    target = a*(S//B)
    # The exact scaled sum of branch resolvents belongs to [low, low+degree).
    count = neg[rows].sum(axis=1) + (low > target)
    amb = np.flatnonzero((low <= target) & (low + rows.shape[1] > target))
    if len(amb):
        P, Q, _ = branch_data(a)
        for i in amb:
            ch = rows[i].tolist()
            q = prod(P[j] for j in ch)
            p = a*q - B*B*sum(Q[j]*(q//P[j]) for j in ch)
            assert p != 0
            count[i] += (p*q < 0)
        exact_fallbacks += len(amb)
    return count

def partitions(n, least=1):
    if not n:
        yield ()
    for s in range(least, min(10, n)+1):
        for rest in partitions(n-s, s):
            yield (s,) + rest

@lru_cache(None)
def choices(s, m):
    seq = combinations_with_replacement(bysize[s], m)
    return np.fromiter((j for t in seq for j in t), dtype=np.int16).reshape(-1, m)

def make_rows(parts):
    blocks = [choices(s, m) for s, m in Counter(parts).items()]
    stride = prod(len(b) for b in blocks)
    indices = np.arange(stride)
    rows = np.empty((stride, len(parts)), dtype=np.int16)
    pos = 0
    for block in blocks:
        stride //= len(block)
        m = block.shape[1]
        rows[:, pos:pos+m] = block[(indices//stride) % len(block)]
        pos += m
    return rows

def screen(rows):
    hits = checksum = 0
    unresolved = []
    stack = [(0, 5*B//2-1, rows)]
    while stack:
        left, right, r = stack.pop()
        if left > right:
            unresolved.extend(map(tuple, r.tolist()))
            continue
        mid = (left+right)//2
        a = 2*mid+1
        c = above(r, a)
        smaller, larger = c == 0, c >= 2
        one = np.flatnonzero(c == 1)
        if len(one):
            d = above(r[one], a+STEP)
            assert np.all((d == 0) | (d == 1))
            nh = int(np.count_nonzero(d == 1))
            # Each hit has exactly one eigenvalue above BOTH rational cuts.
            hits += nh
            checksum += a*nh
            smaller[one] = d == 0
        if smaller.any():
            stack.append((left, mid-1, r[smaller]))
        if larger.any():
            stack.append((mid+1, right, r[larger]))
    assert hits + len(unresolved) == len(rows)
    return hits, checksum, unresolved

profiles = list(partitions(20))
all_unresolved = []
total = skipped = certified = witness_sum = 0
for largest in range(1, 11):
    nt = ns = nh = nu = 0
    for parts in profiles:
        if parts[-1] != largest:
            continue
        rows = make_rows(parts)
        nt += len(rows)
        if parts == (10,10):
            skip = (rows[:,0] == rows[:,1]) & np.isin(rows[:,0], list(comet_arm.values()))
            ns += int(skip.sum())
            rows = rows[~skip]
        h, w, u = screen(rows)
        nh += h
        witness_sum += w
        nu += len(u)
        all_unresolved.extend(u)
    print("largest branch, total, comets skipped, certified >1/512, unresolved:",
          largest, nt, ns, nh, nu, flush=True)
    total += nt
    skipped += ns
    certified += nh

assert total == 2144505 and skipped == 9
assert skipped + certified + len(all_unresolved) == total
print("TOTAL:", total, skipped, certified, len(all_unresolved),
      "sum of successful lower-cut numerators:", witness_sum,
      "exact central determinant fallbacks:", exact_fallbacks, flush=True)

if all_unresolved:
    import sympy as sp
    z = sp.Symbol("z")
    def edges_for(ch):
        edges = []
        def place(parent, t):
            v = len(edges)+1
            edges.append((parent, v))
            for j in children[t]:
                place(v, j)
        for t in ch:
            place(0, t)
        assert len(edges) == 20
        return edges

    def isolate(ch):
        edges = edges_for(ch)
        A = sp.zeros(21)
        for u, v in edges:
            A[u,v] = A[v,u] = 1
        poly = sp.Poly(A.charpoly(z).as_expr(), z)
        roots = [iv for iv, m in poly.intervals(eps=sp.Rational(1,2**65))
                 for _ in range(m)]
        assert len(roots) == 21
        (c,d), (a,b) = roots[-2:]
        return a-d, b-c

    comet_gaps = {k: isolate((t,t)) for k, t in comet_arm.items()}
    for ch in all_unresolved:
        lo, hi = isolate(ch)
        if hi < min(x for x,y in comet_gaps.values()):
            print("COUNTEREXAMPLE:", edges_for(ch), "gap:", (lo,hi),
                  "comet bounds:", comet_gaps, flush=True)
        elif lo <= min(y for x,y in comet_gaps.values()):
            print("OVERLAPPING intervals:", edges_for(ch), (lo,hi), flush=True)
        else:
            print("Isolated noncomet loses:", edges_for(ch), (lo,hi), flush=True)
```
