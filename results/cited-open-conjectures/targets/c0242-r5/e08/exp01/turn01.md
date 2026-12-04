```python
from collections import Counter, defaultdict
from itertools import product
from math import comb
import numpy as np

n = 8207
m = n // 2
T = (-1, 0, 1)
B = [1]
for k in range(1, m + 1):
    B.append(-B[-1] * (n + 1 - k) // k)
H = [b * k * (n - k) // (n * (n - 1)) for k, b in enumerate(B)]

def row(p):
    return {k: (b % p, h % p) for k, (b, h) in enumerate(zip(B, H))
            if b % p or h % p}

r = row(4099)
Drows = [(d, e) for d, e in (r.get(i, (0, 0)) for i in range(5))]
for i, (b, h) in enumerate(Drows):
    assert r.get(9-i, (0, 0)) == ((-b) % 4099, (-h) % 4099)
    assert r.get(4099+i, (0, 0)) == ((-2*b) % 4099, (-2*h) % 4099)
assert set(r) <= set(range(10)) | set(range(4099, 4104))
Ds = [d for d in product(range(-4, 5), repeat=5)
      if all(sum(x * w[j] for x, w in zip(d, Drows)) % 4099 == 0
             for j in (0, 1))]
print("4099 possible D:", Ds)
assert Ds == [(0,)*5]

r = row(8191)
assert set(r) == set(range(17))
assert all(r[i] == r[16-i] for i in range(8))
sums = np.array(list(product(range(-2, 3), repeat=8)), dtype=np.int32)
w = np.array([r[i] for i in range(8)], dtype=np.int32)
base = sums @ w
pair_options = {s: [v for v in product(T, repeat=2) if sum(v) == s]
                for s in range(-2, 3)}
r2 = row(2)
assert set(r2) <= set(range(17))
counts = Counter()
seeds = []
for center in T:
    mask = np.all((base + center * np.array(r[8])) % 8191 == 0, axis=1)
    for s in sums[mask].tolist():
        counts["pair sums + center"] += 1
        for pairs in product(*(pair_options[x] for x in s)):
            a = tuple(x for x, y in pairs) + (center,) + tuple(y for x, y in reversed(pairs))
            counts["split prefixes"] += 1
            diff = [a[i] - a[9-i] for i in range(5)]
            if any(x % 2 for x in diff):
                continue
            counts["4099 linked"] += 1
            if any(sum(a[k]*v[j] for k, v in r2.items()) % 2 for j in (0, 1)):
                continue
            tail = tuple(x//2 for x in diff)
            seeds.append((a, tail))
print("seed funnel:", dict(counts), "both parity rows:", len(seeds))

expected = {(s,)*17 for s in (-1, 1)} | {(0,)*17}
for signs in product((-1, 1), repeat=4):
    left = (0, 0, 0) + signs + (0,)
    expected.add(left + (0,) + tuple(-x for x in reversed(left)))
assert {a for a, _ in seeds} == expected and len(seeds) == 19

states = [(a, dict(zip(list(range(17)) + list(range(4099, 4104)), a + tail)))
          for a, tail in seeds if any(a)]
for p in (4093, 8179, 8171, 8167, 8161):
    assert all(p % i for i in range(2, int(p**0.5)+1))
    if not states:
        break
    r = row(p)
    fixed = set(states[0][1])
    assert all(set(a) == fixed for _, a in states)
    free = sorted(r.keys() - fixed)
    cut = len(free)//2
    L, R = free[:cut], free[cut:]
    def contributions(keys):
        for v in product(T, repeat=len(keys)):
            yield (sum(x*r[k][0] for k, x in zip(keys, v)) % p,
                   sum(x*r[k][1] for k, x in zip(keys, v)) % p), v
    table = defaultdict(list)
    for key, v in contributions(L):
        table[key].append(v)
    right = list(contributions(R))
    out = []
    for seed, a in states:
        b, h = (sum(a[k]*r[k][j] for k in r.keys() & fixed) for j in (0, 1))
        for (u, v), rv in right:
            for lv in table.get(((-b-u) % p, (-h-v) % p), ()):
                out.append((seed, a | dict(zip(free, lv + rv))))
    states = out
    print("prime", p, "new indices", free, "survivors by original seed type",
          dict(Counter("constant" if len(set(s)) == 1 else "antisymmetric"
                       for s, _ in states)), flush=True)
if len(states) <= 10:
    for s, a in states:
        print("surviving prefix and tail:", tuple(a[k] for k in sorted(a) if k < 4093),
              tuple(a[k] for k in sorted(a) if k >= 4093))
```
