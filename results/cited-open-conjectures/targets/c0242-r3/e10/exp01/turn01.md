```python
from collections import defaultdict
from itertools import product
from math import comb, isqrt

n, q, p, order = 8278, 2069, 4139, 8275
primes = (8273, 8269, 4133, 4129)
assert all(all(v % d for d in range(2, isqrt(v) + 1)) for v in (q, p, *primes))

def homogeneous(a, modulus):
    return [
        bits for bits in product(range(2), repeat=a + 1)
        if sum((-1)**i * comb(a, i) * b for i, b in enumerate(bits)) % modulus == 0
    ]

# Orders 2p and 4q exceed 8274. Modulo the respective primes,
# their difference operators are (S^p-1)^2 and (S^q-1)^4.
for a, modulus in ((2, p), (4, q)):
    assert homogeneous(a, modulus) == [(0,) * (a + 1), (1,) * (a + 1)]
anchors = {0, p, n}  # Normalize their common value to zero.
fixed = set()
for u in range(3):
    row = {i*q + u for i in range(5)}
    assert row & anchors
    fixed.update(row)

# Check the coefficients of the orders 4q-1 and 2p-1 by Lucas.
for modulus, blocks in ((q, 4), (p, 2)):
    d = blocks * modulus - 1
    assert d > 8274
    low = [(-1)**u * comb(modulus - 1, u) % modulus for u in range(modulus)]
    assert set(low) == {1}
    print("balance row:", modulus,
          [(-1)**i * comb(blocks - 1, i) for i in range(blocks)])
quarters = [set(range(i*q, (i+1)*q)) for i in range(4)]
for half in range(2):
    H = set(range(half*p, (half+1)*p))
    Q = quarters[2*half] | quarters[2*half + 1]
    assert H ^ Q <= fixed and H & fixed
assert all(Q & fixed for Q in quarters)
assert pow(4, -1, q) * 4 % q == 1

def words(start, columns, old, modulus):
    base = tuple(sum(col[t] for u, col in enumerate(columns) if start+u in old)
                 % modulus for t in range(4))
    table = [(base, frozenset())]
    for u, col in enumerate(columns):
        k = start + u
        if k not in fixed:
            table += [(tuple((v[t]+col[t]) % modulus for t in range(4)), bits | {k})
                      for v, bits in table]
    return table

solutions = [frozenset()]
for modulus in primes:
    a, r = divmod(order, modulus)
    width = r + 4
    assert a in (1, 2) and width < modulus and a*modulus + width == n+1
    cols = [[tuple(((-1)**(b+u-t) * comb(a, b) * comb(r, u-t)) % modulus
                   if 0 <= u-t <= r else 0 for t in range(4))
             for u in range(width)] for b in range(a+1)]
    joined = []
    for old in solutions:
        tables = [words(b*modulus, cols[b], old, modulus) for b in range(a+1)]
        last = defaultdict(list)
        for v, bits in tables.pop():
            last[v].append(bits)
        for parts in product(*tables):
            target = tuple(-sum(v[t] for v, _ in parts) % modulus for t in range(4))
            for match in last.get(target, ()):
                joined.append(old.union(match, *(bits for _, bits in parts)))
    fixed.update(b*modulus+u for b in range(a+1) for u in range(width))
    solutions = joined
    print("join:", modulus, "width:", width, "assigned layers:", len(fixed),
          "assignments:", len(solutions), flush=True)

vary = sorted(set().union(*solutions))
print("possibly occupied assigned layers:", vary)
if len(solutions) <= 32:
    print("joined supports on assigned layers:", [sorted(s) for s in solutions])
print("unassigned reflection pairs:",
      sum(k not in fixed or n-k not in fixed for k in range(n//2)))
```
