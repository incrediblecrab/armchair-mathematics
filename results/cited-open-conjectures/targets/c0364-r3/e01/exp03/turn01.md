```python
from collections import Counter, defaultdict
from functools import cache
from itertools import accumulate, combinations_with_replacement, product
from math import comb

@cache
def K(p, a):
    """Count horizontal-strip chains; p is padded to len(a) parts."""
    if len(a) == 1:
        return int(p == a)
    b = a[:-1]
    target = sum(b)
    # A predecessor q has sum target and p[i+1] <= q[i] <= p[i].
    # Enumerate all but the widest interval; the sum fixes that coordinate.
    j = max(range(len(b)), key=lambda i: p[i] - p[i + 1])
    ranges = [range(p[i + 1], p[i] + 1) for i in range(len(b)) if i != j]
    total = 0
    for v in product(*ranges):
        x = target - sum(v)
        if p[j + 1] <= x <= p[j]:
            total += K(v[:j] + (x,) + v[j:], b)
    return total

def scale(p, m):
    return tuple(m * x for x in p)

def lr_triple(p, a):
    R = tuple(sum(a[i:]) for i in range(len(a)))
    return R[1:], tuple(x for x in p if x), R

def newton_coefficients(values):
    coeffs = []
    while values:
        coeffs.append(values[0])
        values = tuple(y - x for x, y in zip(values, values[1:]))
    return coeffs

for n in (4, 5):
    D = (n - 1) * (n - 2) // 2
    contents = defaultdict(list)
    # Strict dominance at prefix 1 forces max(a) < width <= 6.
    for t in combinations_with_replacement(range(1, 6), n):
        a = t[::-1]
        contents[sum(a)].append((a, tuple(accumulate(a))[:-1]))

    base = Counter()
    by_width = defaultdict(Counter)
    curves = Counter()
    examples = {}
    min_example = None
    for t in combinations_with_replacement(range(7), n - 1):
        p = t[::-1] + (0,)
        if len(set(p) - {0}) < 2:
            continue
        prefixes = tuple(accumulate(p))[:-1]
        for a, ap in contents[sum(p)]:
            if not all(x > y for x, y in zip(prefixes, ap)):
                continue
            k = K(p, a)
            base[k] += 1
            by_width[p[0]]["tested"] += 1
            if min_example is None or (k, sum(p), p, a) < min_example:
                min_example = (k, sum(p), p, a)
            if k != 3:
                continue
            by_width[p[0]]["base_three"] += 1
            values = tuple(K(scale(p, m), scale(a, m)) for m in range(D + 1))
            curves[values] += 1
            if values not in examples or (sum(p), p, a) < examples[values]:
                examples[values] = (sum(p), p, a)

    print(f"n={n} D={D} tested={base.total()} base_three={base[3]}")
    print("width: (tested, base_three)", {
        w: (c["tested"], c["base_three"]) for w, c in sorted(by_width.items())
    })
    print("minimum K, multiplicity, example (p,a):",
          min(base), base[min(base)], min_example[2:])
    for values, count in sorted(curves.items()):
        _, p, a = examples[values]
        print("stretch counts M=0..D:", values, "fibers:", count,
              "example (p,a):", (p, a), "LR (r,rho,R):", lr_triple(p, a))
        if (values == tuple(2*m + 1 for m in range(D + 1)) or
                values == tuple(comb(m + 2, 2) for m in range(D + 1))):
            continue
        coeffs = newton_coefficients(values)
        # Each nonidentical branch can agree at at most D arguments.
        for m in range(2 * D + 1):
            predicted = sum(c * comb(m, i) for i, c in enumerate(coeffs) if i <= m)
            branches = (2*m + 1, comb(m + 2, 2))
            if predicted not in branches:
                actual = K(scale(p, m), scale(a, m))
                reverse_check = K(scale(p, m), scale(a[::-1], m))
                assert actual == reverse_check == predicted
                print("COUNTEREXAMPLE:", lr_triple(p, a), "content:", a,
                      "M:", m, "base:", K(p, a), "stretched:", actual,
                      "conjectured alternatives:", branches)
                break
        else:
            raise AssertionError("No separating argument for two distinct polynomials")
    K.cache_clear()
```
