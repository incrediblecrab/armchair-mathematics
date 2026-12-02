```python
from collections import Counter, defaultdict
from functools import cache

E = (1, 2, 3)

def step(f, s):
    a, b, c = f
    return ((c - 3, b, a + 3), (b, a, c), (a, c, b))[s]

def descent(f, s):
    a, b, c = f
    return (c > a + 3, a > b, b > c)[s]

@cache
def length(f):
    return sum(abs((f[j] - f[i]) // 3) for i, j in ((0, 1), (0, 2), (1, 2)))

@cache
def word(f):
    if f == E:
        return ()
    s = next(s for s in range(3) if descent(f, s))
    return word(step(f, s)) + (s,)

def product(v):
    f = E
    for s in v:
        f = step(f, s)
    return f

@cache
def down(f):
    v = word(f)
    D = frozenset(product(v[:i] + v[i+1:]) for i in range(len(v)))
    assert len(D) == len(v) == length(f)
    assert all(length(g) < len(v) for g in D)
    return D

def digits(f):
    return ''.join(map(str, word(f))) or 'e'

def detail(tag, L, w, x, up, d, s):
    def row(y):
        return (digits(y), y, length(y), d[y], descent(y, s))
    print(tag, "L =", L, "s =", s, "w =", w, "x =", row(x))
    print("upward endpoints (word, window, length, full degree, eligible):")
    print([row(y) for y in sorted(up[x], key=lambda y: (length(y), word(y)))])

I = {E}
w = E
totals = Counter()
shown = set()
print("L |I| maxima zero_maxima positive_above positive_neighbor "
      "eligible_positive_neighbor ineligible_positive_neighbor hits max_q")

for L in range(1, 37):
    s = (L - 1) % 3
    w = step(w, s)
    I = I | {step(x, s) for x in I}
    assert length(w) == L and descent(w, s)
    if L < 4:
        continue

    up = {x: set() for x in I}
    for y in I:
        for x in down(y):
            up[x].add(y)
    d = {x: len(down(x)) + len(up[x]) for x in I}

    # Independent reflection test: a right affine transposition fixes one
    # window column and swaps the residues of the other two. Their shifts
    # are opposite because both window sums are 6.
    buckets = defaultdict(set)
    for x in I:
        for i in range(3):
            buckets[i, x[i], x[(i+1) % 3] % 3].add(x)
    for x in I:
        direct = set().union(*(buckets[i, x[i], x[(i+2) % 3] % 3] for i in range(3)))
        assert direct == down(x) | up[x]
        assert d[x] >= L and d[x] == d[step(x, s)]

    # Reachability tests positivity anywhere above x, even if not adjacent.
    above = {}
    for x in sorted(I, key=length, reverse=True):
        above[x] = d[x] > L or any(above[y] for y in up[x])

    maxima = {x for x in I if descent(x, s)}
    zero = sorted((x for x in maxima if d[x] == L), key=lambda x: (length(x), word(x)))
    counts = Counter()
    for x in zero:
        positive = {y for y in up[x] if d[y] > L}
        eligible = {y for y in positive if descent(y, s)}
        counts.update({
            'above': int(above[x]), 'pos': int(bool(positive)),
            'elig': int(bool(eligible)), 'inelig': int(bool(positive - eligible)),
            'hit': int(bool(positive) and not eligible),
        })
        if above[x] and not positive:
            raise AssertionError(("positive above but no ordinary positive neighbor", L, x))
        tag = ("FIRST HIT" if positive and not eligible else
               "FIRST MIXED" if eligible and positive - eligible else
               "FIRST ELIGIBLE-ONLY" if eligible else None)
        if tag and tag not in shown:
            detail(tag, L, w, x, up, d, s)
            shown.add(tag)

    counts.update({'vertices': len(I), 'maxima': len(maxima), 'zero': len(zero)})
    totals.update(counts)
    print(L, len(I), len(maxima), len(zero), counts['above'], counts['pos'],
          counts['elig'], counts['inelig'], counts['hit'], max(d.values()) - L)

print("Totals over (L,x):", dict(totals))
```
