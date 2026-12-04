```python
from math import gcd
import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import maximum_bipartite_matching

def shifts(b, n):
    full = (1 << n) - 1
    return [((b << s) & full) | (b >> (n - s)) for s in range(n)]

def affine_orbit(b, n):
    points = [i for i in range(n) if b >> i & 1]
    return {t for u in range(1, n) if gcd(u, n) == 1
            for t in shifts(sum(1 << ((u*i) % n) for i in points), n)}

def select(n, k, quota):
    # One shift per affine orbit of B: even swapping the two families
    # cannot identify two selected cases. Exclude affine images of intervals.
    seen = affine_orbit((1 << (n-k)) - 1, n)
    candidates = []
    for b in range(1 << n):
        if b.bit_count() != n-k or b in seen:
            continue
        seen.update(affine_orbit(b, n))
        tr = shifts(b, n)
        if len(set(tr)) != n:
            continue
        choices = []
        for s in range(1, n):
            union = b | tr[s]
            extra = sum(t & union == t for t in tr) - 2
            choices.append((-extra, union.bit_count(), b, s))
        candidates.append(min(choices))
    assert len(candidates) >= quota
    return sorted(candidates)[:quota]

def test(n, k, b, s, extra):
    masks = np.arange(1 << n, dtype=np.int32)
    tr = shifts(b, n)
    has_translate = np.zeros(len(masks), dtype=bool)
    for t in tr:
        has_translate |= (masks & t) == t
    L = (masks & b) == b
    R = (masks & tr[s]) == tr[s]
    left, right = masks[L & ~R], masks[R & ~L]
    conflict = ~has_translate[right[:, None] & left[None, :]]
    mate = maximum_bipartite_matching(csr_matrix(conflict), perm_type="column")
    matched = np.flatnonzero(mate >= 0)
    mu = len(matched)
    assert len(left) == len(right) == len(mate)
    assert len(set(mate[matched])) == mu and conflict[matched, mate[matched]].all()
    gain = len(right) - mu
    print(n, k, hex(b), s, extra, len(right), int(conflict.sum()), mu, (1 << k) + gain)

    if gain:
        # Alternating reachability from unmatched right vertices.
        X = mate < 0
        while True:
            N = conflict[X].any(axis=0)
            Xnew = X.copy()
            Xnew[matched] |= N[mate[matched]]
            if np.array_equal(Xnew, X):
                break
            X = Xnew
        assert int(X.sum()) - int(N.sum()) == gain
        F = np.concatenate((np.setdiff1d(masks[L], left[N]), right[X]))
        assert len(np.unique(F)) == len(F) == (1 << k) + gain
        intersections = F[:, None] & F[None, :]
        passes = np.zeros(intersections.shape, dtype=bool)
        for t in tr:
            passes |= (intersections & t) == t
        assert passes.all()
        # F is right[X] plus all members of L compatible with every set in right[X].
        print("WITNESS n,B,s =", n, [i for i in range(n) if b >> i & 1], s)
        print("added right set masks =", list(map(int, right[X])))
        print("|X|, |N(X)|, |F|, verified ordered pairs =",
              int(X.sum()), int(N.sum()), len(F), passes.size)
    return gain

print("n k=n-|B| B_mask shift extra_translates exclusive_side edges matching optimum_in_union")
gains = []
for n in range(13, 17):
    for k in (7, 8, 9):
        quota = 2 if (k-7) == (n-13+2) % 3 else 3
        for neg_extra, _, b, s in select(n, k, quota):
            gains.append(test(n, k, b, s, -neg_extra))
assert len(gains) == 32
print("cases =", len(gains), "perfect =", gains.count(0), "largest gain =", max(gains))
```
