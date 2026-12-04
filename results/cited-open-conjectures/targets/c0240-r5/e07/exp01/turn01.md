```python
from math import gcd
from random import Random
from collections import Counter

def positions(mask, n):
    return [i for i in range(n) if mask >> i & 1]

def translates(mask, n):
    full = (1 << n) - 1
    return [((mask << t) & full) | (mask >> (n - t)) for t in range(n)]

def rank(cols):
    pivots = {}
    for x in cols:
        while x:
            i = x.bit_length() - 1
            if i not in pivots:
                pivots[i] = x
                break
            x ^= pivots[i]
    return len(pivots)

def find_basis(A, n):
    base = positions(A, n)
    k = len(base)
    if not k:
        return (0,) * n
    witnesses = sorted(set(translates(A, n)))
    at = [[j for j, W in enumerate(witnesses) if W >> i & 1] for i in range(n)]
    labels = [0] * n
    spans = [frozenset([0]) for _ in witnesses]
    def extend(sp, i, v):
        out = sp.copy()
        for j in at[i]:
            s = sp[j]
            out[j] = s.union(x ^ v for x in s)
        return out
    for j, i in enumerate(base):
        labels[i] = 1 << j
        spans = extend(spans, i, labels[i])
    remaining = [i for i in range(n) if not (A >> i & 1)]
    alphabet = set(range(1, 1 << k))
    rng = Random(n * 65536 + A)
    for _ in range(80):
        budget = 200
        def search(todo, sp):
            nonlocal budget
            if not todo:
                return tuple(labels)
            if budget <= 0:
                return None
            budget -= 1
            best = None
            for i in todo:
                options = alphabet.difference(*(sp[j] for j in at[i]))
                if not options:
                    return None
                if best is None or len(options) < len(best):
                    chosen, best = i, options
            rest = [i for i in todo if i != chosen]
            values = sorted(best)
            rng.shuffle(values)
            for v in values:
                labels[chosen] = v
                ans = search(rest, extend(sp, chosen, v))
                if ans is not None:
                    return ans
                if budget <= 0:
                    break
            return None
        rng.shuffle(remaining)
        out = search(remaining, spans)
        if out is not None:
            return out
    raise RuntimeError(("search budget exhausted, not an impossibility certificate", n, A))

def dual(A, labels):
    n = len(labels)
    inside = positions(A, n)
    outside = [i for i in range(n) if not (A >> i & 1)]
    coeff = {0: 0}
    for j, i in enumerate(inside):
        coeff.update({x ^ labels[i]: c | (1 << j) for x, c in coeff.items()})
    assert len(coeff) == 1 << len(inside)
    out = [0] * n
    for j, i in enumerate(outside):
        out[i] = 1 << j
        for h in positions(coeff[labels[i]], len(inside)):
            out[inside[h]] |= 1 << j
    return tuple(out)

def atlas(n):
    full = (1 << n) - 1
    result = {}
    roots = 0
    for A in sorted(range(full + 1), key=lambda x: (x.bit_count(), x)):
        if A in result:
            continue
        L = find_basis(A, n)
        D = dual(A, L)
        roots += 1
        for a in range(1, n):
            if gcd(a, n) != 1:
                continue
            for b in range(n):
                perm = [(a*i + b) % n for i in range(n)]
                T = sum(1 << perm[i] for i in positions(A, n))
                if T in result:
                    continue
                l, d = [0]*n, [0]*n
                for i, j in enumerate(perm):
                    l[j], d[j] = L[i], D[i]
                result[T], result[full ^ T] = tuple(l), tuple(d)
    print("basis searches up to affine maps and complement:", n, roots, flush=True)
    return result

def lift(B, m, atlas_m):
    lo, hi = B & ((1 << m) - 1), B >> m
    P, Q = lo | hi, lo & hi
    u, v = atlas_m[P], atlas_m[Q]
    return u + tuple(x | (y << P.bit_count()) for x, y in zip(u, v))

def verify_atlas(n, tab):
    assert len(tab) == 1 << n
    checks = 0
    for A in range(1 << n):
        k, L = A.bit_count(), tab[A]
        assert len(L) == n and all(0 <= v < 1 << k for v in L)
        for W in translates(A, n):
            assert rank(L[i] for i in positions(W, n)) == k, (n, A, W)
            checks += 1
    print("verified (modulus, labelled masks, translate ranks):", n, len(tab), checks, flush=True)

a7 = atlas(7)
verify_atlas(7, a7)
a13 = atlas(13)
verify_atlas(13, a13)
a14 = {A: lift(A, 7, a7) for A in range(1 << 14)}
verify_atlas(14, a14)

for n, B, tab in [
    (26, [0,2,4,5,8,10,12,13,14,17,18,21,24], a13),
    (28, [0,1,3,6,8,10,13,14,16,17,20,21,24,26], a14),
]:
    mask = sum(1 << i for i in B)
    L = lift(mask, n//2, tab)
    ranks = Counter(rank(L[i] for i in positions(W, n)) for W in translates(mask, n))
    assert ranks == {len(B): n}
    print("lifted example:", dict(n=n, B=B, binary_columns=L,
          rank_histogram=dict(ranks), coset_bound=1 << (n-len(B))), flush=True)
```
