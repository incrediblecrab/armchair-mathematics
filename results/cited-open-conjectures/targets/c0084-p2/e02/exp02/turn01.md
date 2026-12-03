```python
from collections import Counter
from itertools import combinations
from math import factorial

def check(n):
    e = tuple(range(1, n + 1))
    # (i,j,k) denotes the reflection in e_i - k*e_j, indexed from zero.
    T = [(i, j, k) for i, j in combinations(range(n), 2) for k in (1, -1)]
    S = [(i, i + 1, 1) for i in range(n - 1)] + [(n - 2, n - 1, -1)]
    s2 = S[1]
    J = [s for s in S if s != s2]

    def right(u, t):
        i, j, k = t
        v = list(u)
        v[i], v[j] = k * u[j], k * u[i]
        return tuple(v)

    def compose(v, u):
        return tuple(v[a - 1] if a > 0 else -v[-a - 1] for a in u)

    def positive_image(u, t):
        i, j, k = t
        a, b = u[i], -k * u[j]
        return (a if abs(a) < abs(b) else b) > 0

    def length(u):
        return sum(not positive_image(u, t) for t in T)

    def longest(gens):
        u = e
        while (s := next((a for a in gens if positive_image(u, a)), None)) is not None:
            u = right(u, s)
        return u

    def lower_interval(u):
        reverse_word = []
        while u != e:
            s = next(a for a in S if not positive_image(u, a))
            reverse_word.append(s)
            u = right(u, s)
        I = {e}
        for s in reversed(reverse_word):
            I |= {right(v, s) for v in I}
        return I

    w0, x = longest(S), longest(J)
    w = right(w0, s2)
    I = lower_interval(w)
    excluded = {compose(w0, v) for v in lower_interval(x)}
    assert I.isdisjoint(excluded)
    assert len(I) + len(excluded) == 2**(n - 1) * factorial(n)
    assert all(set(u[:2]) == {-1, -2} for u in excluded)
    assert all(set(u[:2]) != {-1, -2} for u in I)

    def maximal(u):
        return all(not positive_image(u, s) for s in J)

    assert x in I and maximal(x) and maximal(w)
    reflections = {t: right(e, t) for t in T}

    def degree(u):
        return sum(compose(r, u) in I for r in reflections.values())

    L, lx = length(w), length(x)
    up = {}
    for t, r in reflections.items():
        y = compose(r, x)
        if y in I and length(y) > lx:
            up[t] = (y, degree(y))
    eligible = [(t, y, d) for t, (y, d) in up.items() if maximal(y)]
    crossing = {t for t in T if t[0] < 2 <= t[1]}
    print(f"D{n}: |I_w|={len(I)}, excluded={len(excluded)}, "
          f"length(x,w)=({lx},{L}), degree(x)={degree(x)}")
    print("  Upward labels exactly the crossing roots:", up.keys() == crossing,
          "; upward full-degree histogram:", dict(Counter(d for y, d in up.values())))
    print("  Complete eligible list (root, signed images, length, defect):",
          [(f"e{i+1}{'-' if k == 1 else '+'}e{j+1}", y, length(y), d-L)
           for (i, j, k), y, d in eligible])
    if n == 4:
        print("  Signed images: x =", x, "w =", w)

for n in range(4, 8):
    check(n)
```
