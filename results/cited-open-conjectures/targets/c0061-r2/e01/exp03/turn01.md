```python
from collections import defaultdict
from functools import cache
from itertools import combinations, permutations, product
from math import factorial, prod
from operator import add

def minus_endpoint(lam):
    n = len(lam)
    delta = tuple(reversed(range(n)))
    pairs = tuple(combinations(range(n), 2))
    out = defaultdict(int)
    for r in permutations(delta):
        b = tuple(map(add, lam, r))
        if len(set(b)) != n:
            continue
        parity = sum((r[i] < r[j]) ^ (b[i] < b[j]) for i, j in pairs) % 2
        out[tuple(sorted(b, reverse=True))] += 1 - 2 * parity
    return {b: c for b, c in out.items() if c}

def plus_endpoint(lam):
    # Keys are strictly decreasing alternant exponents b = mu + delta.
    # In rank k, multiply by x_k^lam_k prod_{i<k}(x_i+x_k),
    # then extend the previous alternation to S_k. The new factor
    # is symmetric in the first k-1 variables, so this straightens once.
    state = {(): 1}
    for k, last in enumerate(lam, 1):
        choices = [(inc, last + k - 1 - sum(inc))
                   for inc in product((0, 1), repeat=k-1)]
        out = defaultdict(int)
        for b, c in state.items():
            for inc, z in choices:
                a = tuple(map(add, b, inc))
                if len(set(a)) != k-1 or z in a:
                    continue
                j = k-1
                while j and a[j-1] < z:
                    j -= 1
                key = a[:j] + (z,) + a[j:]
                out[key] += -c if (k-1-j) % 2 else c
        state = {b: c for b, c in out.items() if c}
    return state

def degree_certificate(lam, beta):
    # Independent target-only reconstruction from prod_{i<j}(x_i+t*x_j).
    @cache
    def weights(r):
        if not r:
            return (1,)
        k = len(r)
        if min(r) < 0 or max(r) >= k:
            return ()
        later = k-1-r[0]
        coeff = [0] * (1 + k*(k-1)//2)
        for chosen in combinations(range(k-1), later):
            rem = list(r[1:])
            for j in chosen:
                rem[j] -= 1
            for d, c in enumerate(weights(tuple(rem))):
                coeff[later+d] += c
        return tuple(coeff)

    n = len(lam)
    pairs = tuple(combinations(range(n), 2))
    coeff = [0] * (1 + len(pairs))
    for p in permutations(range(n)):
        r = tuple(beta[j] - v for j, v in zip(p, lam))
        if min(r) < 0 or max(r) >= n:
            continue
        sign = (-1)**sum(p[i] > p[j] for i, j in pairs)
        for d, c in enumerate(weights(r)):
            coeff[d] += sign*c
    return coeff

for n in (8, 9):
    delta = tuple(reversed(range(n)))
    pairs = tuple(combinations(range(n), 2))
    dim_den = prod(j-i for i, j in pairs)

    def dim_num(b):
        return prod(b[i]-b[j] for i, j in pairs)

    def partition(b):
        return tuple(v-d for v, d in zip(b, delta))

    for pattern in ((2,), (2, 2, 3)):
        gaps = tuple(pattern[i % len(pattern)] for i in range(n-1))
        lam = tuple(sum(gaps[i:]) for i in range(n))
        minus = minus_endpoint(lam)
        plus = plus_endpoint(lam)
        assert all(c > 0 for c in plus.values())
        # Evaluate both complete Schur expansions at x_1=...=x_n=1.
        assert sum(c*dim_num(b) for b, c in minus.items()) == factorial(n)*dim_den
        assert sum(c*dim_num(b) for b, c in plus.items()) == 2**len(pairs)*dim_num(lam)

        ranked = sorted(minus, key=lambda b: (-abs(minus[b]), b))
        support = plus.keys() | minus.keys()

        def result(b):
            m, p = minus.get(b, 0), plus.get(b, 0)
            assert (p-m) % 2 == 0
            return partition(b), m, p, (p+m)//2, (p-m)//2

        def smaller_parity(b):
            return (plus.get(b, 0)-abs(minus.get(b, 0)))//2

        print("n, gaps, lambda:", n, gaps, lam)
        print("nonzero counts at -1, +1:", len(minus), len(plus))
        print("example format: (mu, C(-1), C(1), even sum, odd sum)")
        print("largest |C(-1)| example:", result(ranked[0]))
        print("100th |C(-1)|:", abs(minus[ranked[99]]))
        for label, keys in (("top100", ranked[:100]), ("all nonzero endpoints", support)):
            worst = min(keys, key=lambda b: (smaller_parity(b), -abs(minus.get(b, 0)), b))
            sums = [min(result(b)[-2:]) for b in keys]
            print(label, "tested, negative, zero, min, max of smaller parity sum:",
                  len(sums), sum(v < 0 for v in sums), sums.count(0), min(sums), max(sums))
            print("minimum example:", result(worst))
        bad = [b for b in ranked if smaller_parity(b) < 0]
        if bad:
            b = min(bad, key=lambda b: (smaller_parity(b), b))
            coeff = degree_certificate(lam, b)
            assert sum(coeff) == plus.get(b, 0)
            assert sum((-1)**d*c for d, c in enumerate(coeff)) == minus[b]
            print("COUNTEREXAMPLE lambda, mu, nonzero (degree, coefficient):",
                  lam, partition(b), [(d, c) for d, c in enumerate(coeff) if c])
        print(flush=True)
```
