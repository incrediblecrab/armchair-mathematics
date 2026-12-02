```python
from collections import defaultdict
from itertools import accumulate, combinations
from math import comb

L = tuple(range(36, -1, -2))
M = (20,) + (18,) * 17 + (16,)

def schur_block(lam, mu):
    n = len(lam)
    D = comb(n, 2)
    # In the alternant, factor t*x_j from each (x_i + t*x_j).
    # Selecting i->j then changes the exponents by e_i-e_j and costs 1/t.
    base = [v + i for i, v in enumerate(lam)]
    target = [v + n - 1 - i for i, v in enumerate(mu)]
    cap = list(accumulate(b - a for a, b in zip(base, target)))
    # cap[i] bounds the number of open edges: no permutation can place
    # more than the largest i+1 target exponents in the first i+1 slots.
    assert min(cap) >= 0 and cap[-1] == 0
    dp = {(0, (), 0): 1}
    for i, a in enumerate(base):
        nxt = defaultdict(int)
        for (used, pending, degree), weight in dp.items():
            if not weight:
                continue
            # Each old source may end at most one edge at vertex i.
            # Sources with equal residual counts still give distinct choices.
            for inc in range(len(pending) + 1):
                for closed in combinations(range(len(pending)), inc):
                    rem = [v - (h in closed) for h, v in enumerate(pending)]
                    rem = [v for v in rem if v]
                    for j, b in enumerate(target):
                        if used & (1 << j):
                            continue
                        out = b - a + inc
                        if not 0 <= out <= n - i - 1 or sum(rem) + out > cap[i]:
                            continue
                        sign = (-1) ** (j - (used & ((1 << j) - 1)).bit_count())
                        new = tuple(sorted(rem + ([out] if out else [])))
                        nxt[used | (1 << j), new, degree + out] += sign * weight
        dp = nxt
    return {D - e: v for (used, pending, e), v in dp.items() if v}

def multiply(p, q):
    r = defaultdict(int)
    for i, a in p.items():
        for j, b in q.items():
            r[i + j] += a * b
    return {i: a for i, a in r.items() if a}

p = schur_block(L, M)
print("One-block nonzero (degree, coefficient):", sorted(p.items()))
print("p(1), p(-1):", sum(p.values()), sum((-1)**i * a for i, a in p.items()))
print("k | boundary prefix differences | odd coefficient sum | most negative (degree, coefficient)")
power = {0: 1}
for k in range(1, 6):
    n = 19 * k
    lam = tuple(range(2*n - 2, -1, -2))
    mu = tuple(v + 38*b for b in reversed(range(k)) for v in M)
    diff = list(accumulate(x - y for x, y in zip(lam, mu)))
    assert len(mu) == n and all(x >= y for x, y in zip(mu, mu[1:]))
    assert min(diff) >= 0 and diff[18::19] == [0] * k
    h = 38 * (k - 1)
    shifted = schur_block(tuple(v + h for v in L), tuple(v + h for v in M))
    assert shifted == p
    power = multiply(power, shifted)
    odd = sum(a for i, a in power.items() if i % 2)
    print(k, diff[18::19], odd, min(power.items(), key=lambda z: (z[1], z[0])))
    assert 2 * odd == 153**k - 193**k
```
