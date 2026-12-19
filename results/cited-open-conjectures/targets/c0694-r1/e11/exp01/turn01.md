```python
from collections import Counter
from functools import cache
from math import comb, factorial, prod

n, p = 64, 7
nu = (25, 9) + (2,) * 7 + (1,) * 16  # self-conjugate, diagonal hooks 49 and 15
content = sum(x * (x + 1) // 2 - i * x for i, x in enumerate(nu, 1))
assert sum(nu) == n and content == 0 and comb(n, 2) == 2016

def vp(x):
    v = 0
    while x % p == 0:
        x //= p
        v += 1
    return v

v = [0] + [vp(i) for i in range(1, n + 1)]
V = sum(v)
assert V == 10 and vp(2016) == 1

# Try just a_nu = 7^10*c, with every other coefficient zero.
# For v7(Z_lambda) >= 1 the congruence then holds for EVERY integer c.
# Enumerate every type; retain precisely those requiring a character value.
hist = Counter()
active = []
parts = []
mult = [0] * (n + 1)

def enumerate_types(left, cap, vc):
    if left == 0:
        vz = V - vc
        assert vz >= 0
        hist[vz] += 1
        if vz == 0:
            active.append(tuple(parts))
        return
    for d in range(min(left, cap), 0, -1):
        parts.append(d)
        mult[d] += 1
        # Centralizer order is prod_d d^m_d m_d!.
        enumerate_types(left - d, d, vc + v[d] + v[mult[d]])
        mult[d] -= 1
        parts.pop()

enumerate_types(n, n, 0)
counts = [1] + [0] * n
for d in range(1, n + 1):
    for j in range(d, n + 1):
        counts[j] += counts[j - d]
assert sum(hist.values()) == counts[n]
print("types:", counts[n], "histogram by v7(class size):", sorted(hist.items()))

r = len(nu)
start = sum(1 << (x + r - i) for i, x in enumerate(nu, 1))

@cache
def degree(mask):
    beads = [i for i in range(mask.bit_length()) if (mask >> i) & 1][::-1]
    shape = [b - r + i for i, b in enumerate(beads, 1)]
    hooks = prod(x - j + 1 + sum(y >= j for y in shape[i + 1:])
                 for i, x in enumerate(shape) for j in range(1, x + 1))
    return factorial(sum(shape)) // hooks

@cache
def mn(mask, cycles):
    if not cycles or cycles[0] == 1:
        return degree(mask)
    k, tail = cycles[0], cycles[1:]
    targets = (mask >> k) & ~mask
    value = 0
    while targets:
        lo = targets & -targets
        targets -= lo
        hi = lo << k
        height = (mask & (hi - 2 * lo)).bit_count()
        value += (-1)**height * mn(mask ^ hi ^ lo, tail)
    return value

rows = []
choices = set(range(p))
F = factorial(n)
for lam in active:
    m = Counter(lam)
    centralizer = prod(d**a * factorial(a) for d, a in m.items())
    Z = F // centralizer
    assert Z * centralizer == F and Z % p != 0
    chi = mn(start, lam)
    choices &= {c for c in range(p) if (c * chi - 1) % p == 0}
    rows.append((lam, Z, chi))
    print("type", sorted(m.items()), "Z mod 7", Z % p, "chi", chi, "chi mod 7", chi % p)

if choices:
    c = min(choices)
    a = p**V * c
    for lam, Z, chi in rows:
        assert (a * chi - p**V) % p**(V + 1 - vp(Z)) == 0
        assert (Z * (1 - c * chi)) % p == 0
    automatic = sum(k for vz, k in hist.items() if vz >= 1)
    assert automatic + len(rows) == counts[n]
    print("PASS: nu =", nu, "content =", content, "c =", c, "a_nu =", a,
          "all other a = 0; explicit MN checks =", len(rows),
          "automatic divisibility checks =", automatic)
else:
    print("Single-column restriction failed; unrestricted system not decided.")
```
