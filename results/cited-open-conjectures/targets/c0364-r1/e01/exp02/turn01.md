```python
from functools import cache
from itertools import accumulate, combinations_with_replacement, product
from math import comb

@cache
def predecessors(rho, size):
    # Interlacing is Lemma 4.5. After removing the largest letter,
    # at most len(rho)-1 rows can remain by column strictness.
    target = sum(rho) - size
    ranges = [range(lo, hi + 1) for hi, lo in zip(rho, rho[1:])]
    return tuple(b for b in product(*ranges) if sum(b) == target)

@cache
def K(rho, a):
    if len(a) == 1:
        return int(rho == a)
    return sum(K(b, a[:-1]) for b in predecessors(rho, a[-1]))

hits = []
total = 0
for n in (5, 6, 7):
    by_size = {}
    for ascending in combinations_with_replacement(range(9), n):
        a = ascending[::-1]
        by_size.setdefault(sum(a), []).append((a, tuple(accumulate(a))[:-1]))

    for long_block in range(3):  # top, middle, bottom
        lengths = [1, 1, 1]
        lengths[long_block] = n - 2
        tested = eligible_shapes = 0
        witness = None
        maximum = 0
        for p, q in product(range(1, 5), repeat=2):
            rho = tuple(x for x, m in zip((p + q, q, 0), lengths)
                        for _ in range(m))
            bounds = tuple(accumulate(rho))[:-1]
            before = tested
            for a, prefixes in by_size.get(sum(rho), ()):
                if not all(x < y for x, y in zip(prefixes, bounds)):
                    continue
                value = K(rho, a)  # uncapped, so the minimum is exact
                tested += 1
                item = (value, sum(rho), rho, a)
                if witness is None or item < witness:
                    witness = item
                maximum = max(maximum, value)
                if value == 3:
                    hits.append((rho, a))
            eligible_shapes += tested > before
        total += tested
        print("n", n, "block", ("top", "middle", "bottom")[long_block],
              "eligible_shapes/16", eligible_shapes, "pairs", tested,
              "min,size,rho,a", witness, "max", maximum)

print("total pairs", total, "base-three hits", len(hits))
for rho, a in hits:
    lam = tuple(sum(a[i+1:]) for i in range(len(a)))
    nu = tuple(x + y for x, y in zip(lam, a))
    print("LR triple (lambda,mu,nu)", (lam, rho, nu), "content", a)
    d = len(a) - 2
    for M in range(2, 2*d - 1):
        value = K(tuple(M*x for x in rho), tuple(M*x for x in a))
        predictions = (2*M + 1, comb(M + 2, 2))
        print("M", M, "exact", value, "predictions", predictions)
        if value not in predictions:
            break
```
