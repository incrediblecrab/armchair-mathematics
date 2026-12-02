```python
from collections import Counter
from itertools import combinations, product
from math import comb

O = (0, 0, 0)
E = ((1, 0, 0), (0, 1, 0), (0, 0, 1))

def scale(v, t, p):
    return tuple(t * x % p for x in v)

def combine(v, w, t, p):
    return tuple((x + t * y) % p for x, y in zip(v, w))

def direction(v, p):
    return scale(v, pow(next(x for x in v if x), -1, p), p)

def certify(p, reps, expected):
    A = {O, *reps, *(scale(v, -1, p) for v in reps)}
    assert len(A) == p and {O, *E} <= A
    counts = Counter(direction(combine(v, w, -1, p), p)
                     for v, w in combinations(sorted(A), 2))
    assert set(counts) == expected and sum(counts.values()) == comb(p, 2)
    print(f"p={p}: A = {{0}} plus +/-{reps}; frame (0,e1,e2,e3) determinant=1")
    print(f"{len(counts)} directions (normalized vector, unordered secant count):",
          sorted(counts.items()))

def exhaust(p):
    vectors = [v for v in product(range(p), repeat=3) if v != O]
    normalized = {v: direction(v, p) for v in vectors}
    labels = sorted(set(normalized.values()))
    bits = {d: 1 << i for i, d in enumerate(labels)}
    bit = {v: bits[d] for v, d in normalized.items()}

    def joins(v, w):
        return bit[combine(v, w, 1, p)] | bit[combine(v, w, -1, p)]

    base = 0
    for v in E:
        base |= bit[v]
    for v, w in combinations(E, 2):
        base |= joins(v, w)

    # Identify only v and -v when choosing pairs, not all scalar multiples.
    pool = [v for v in vectors if v < scale(v, -1, p) and v not in E]
    assert len(pool) == (p**3 - 1) // 2 - 3
    single = {}
    for v in pool:
        mask = bit[v]
        for e in E:
            mask |= joins(v, e)
        single[v] = mask

    extra = (p - 1) // 2 - 3
    hist = Counter()
    best = len(labels) + 1
    for extension in combinations(pool, extra):
        mask = base
        for v in extension:
            mask |= single[v]
        for v, w in combinations(extension, 2):
            mask |= joins(v, w)
        n = mask.bit_count()
        hist[n] += 1
        if n < best:
            best, witness, best_mask = n, E + extension, mask

    assert hist.total() == comb(len(pool), extra)
    print(f"p={p}: {hist.total()} normalized configurations; minimum={best}; "
          f"minimizers={hist[best]}; histogram={dict(sorted(hist.items()))}")
    certify(p, witness, {d for d in labels if best_mask & bits[d]})

p = 13
H = (1, 5, 8, 12)
expected = set(E) | {combine(v, w, -t, p) for v, w in combinations(E, 2) for t in H}
assert len(expected) == 15
certify(p, E + tuple(scale(e, 5, p) for e in E), expected)

for p in (7, 11):
    exhaust(p)
```
