```python
from fractions import Fraction as R
from itertools import combinations, product
from math import isqrt, prod
from collections import Counter

J = (2, 7, 30, 65)
seeds = {R(0), R(24, 121), R(120, 121)}
starts = range(-4, 3)
f4 = prod(J)
f3 = sum(prod(c) for c in combinations(J, 3))

def F(t):
    return prod(1 + j*t for j in J)

def square(n):
    return n >= 0 and isqrt(n)**2 == n

def rational_square(x):
    return square(x.numerator) and square(x.denominator)

def fourth_roots(xs):
    x, y, z = xs
    magnitudes = []
    for t in xs:
        v = F(t)
        assert rational_square(v)
        magnitudes.append(R(isqrt(v.numerator), isqrt(v.denominator)))
    for heights in product(*(sorted({h, -h}) for h in magnitudes)):
        if next((h for h in heights if h), 0) < 0:
            continue
        u, v, w = heights
        sec = (v-u)/(y-x)
        c = ((w-v)/(z-y) - sec)/(z-x)
        b = sec - c*(x+y)
        a = u - x*(b+c*x)
        L = lambda t: a + t*(b+c*t)
        assert tuple(map(L, xs)) == heights
        assert f4 != c*c  # f4 is not a rational square
        r = (2*b*c-f3)/(f4-c*c) - (x+y+z)
        assert F(r) == L(r)**2
        yield r

def generate(pool, first_new=frozenset()):
    roots, from_new_only = set(), set()
    triples = choices = repeats = 0
    for xs in combinations(sorted(pool), 3):
        triples += 1
        for r in fourth_roots(xs):
            choices += 1
            repeats += r in xs
            roots.add(r)
            if set(xs) <= first_new:
                from_new_only.add(r)
    print("triples, sign choices, repeated input roots, distinct outputs, distinct new:",
          triples, choices, repeats, len(roots), len(roots-pool))
    if first_new:
        print("distinct new from triples using only round-1 new slopes:",
              len(from_new_only-pool))
    return roots-pool

benchmark = [i for i in range(70) if square(1+24*i)]
target = len(benchmark)+1
print("benchmark indices:", benchmark, "win threshold:", target)

def scan(r):
    # A zero at index 2 cannot normalize the scale; use another anchor in that case.
    p = next(j for j in J if 1+j*r)
    good = tuple(j for j in J if rational_square((1+j*r)/(1+p*r)))
    slope = r/(1+p*r)
    A, B = slope.numerator, slope.denominator
    q = A*B
    assert q != 0
    values = {n: B*B+(n-p)*q for n in range(-4, 72)}
    assert tuple(j for j in J if square(values[j])) == good
    hits = {n for n, value in values.items() if square(value)}
    windows = []
    for s in starts:
        indices = tuple(i for i in range(70) if s+i in hits)
        windows.append((len(indices), s, values[s], q, indices))
        if len(indices) >= target:
            print("WIN: N,a,q,r,start,(index,root):", 70, values[s], q, str(r), s,
                  [(i, isqrt(values[s]+i*q)) for i in indices])
    return p, good, windows

def summarize(label, slopes, detail=False):
    anchors, maxima, counts = Counter(), Counter(), Counter()
    best = None
    for r in sorted(slopes):
        p, good, windows = scan(r)
        peak = max(w[0] for w in windows)
        anchors[len(good)] += 1
        maxima[peak] += 1
        counts.update(w[0] for w in windows)
        if detail or p != 2:
            print(label, "r =", str(r), "pivot =", p, "square anchors =", good,
                  "window counts =", [w[0] for w in windows])
        for k, s, a, q, indices in windows:
            key = (-k, abs(q), abs(a), s, r)
            if best is None or key < best[0]:
                best = (key, (str(r), s, a, q, indices))
    print(label, "distinct slopes by number of square anchors:", sorted(anchors.items()))
    print(label, "distinct slopes by best window:", sorted(maxima.items()))
    print(label, "all seven windows per slope by hit count:", sorted(counts.items()))
    if best:
        print(label, "best example (r,start,a,q,relative hit indices):", best[1])

round1 = generate(seeds)
summarize("round 1", round1, True)
round2 = generate(seeds | round1, round1)
summarize("round 2", round2)
```
