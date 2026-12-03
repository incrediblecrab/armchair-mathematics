```python
from collections import Counter, defaultdict
from fractions import Fraction
from math import factorial, lcm, prod

G = 2**16 * prod(2**(2*i) - 1 for i in range(1, 5))
H = factorial(10)

def canon(x):
    return min(x, x ^ 1023)  # quotient by the all-ones vector

def parity(x):
    return x.bit_count() & 1

def perm_table(p):
    t = [0] * 512
    for x in range(1, 512):
        b = x & -x
        t[x] = t[x ^ b] ^ (1 << p[b.bit_length() - 1])
    return tuple(map(canon, t))

# Odd subsets a modulo complement label refinements
# Q_a(x) = wt(x)/2 + a.x on the fully deleted module.
# T_v sends a to a + (1 + Q_a(v))v. Here v has weight four.
v = 15
tau = tuple(a ^ v if not parity(a & v) else a for a in range(512))
gens = (perm_table([1, 0, *range(2, 10)]),
        perm_table([*range(1, 10), 0]), tau)
base = tuple(sorted(canon(1 << i) for i in range(10)))
frames = [base]
seen = {base}
for f in frames:
    for s in gens:
        y = tuple(sorted(s[a] for a in f))
        if y not in seen:
            seen.add(y)
            frames.append(y)
assert len(frames) * H == G

def partitions(n, lo=1):
    if n == 0:
        yield ()
    for k in range(lo, n + 1):
        for rest in partitions(n-k, k):
            yield (k,) + rest

def representative(lam):
    p = []
    for k in lam:
        j = len(p)
        p.extend([*range(j + 1, j + k), j])
    return perm_table(p)

def restriction_type(t, frame):
    remaining = set(frame)
    lengths = []
    while remaining:
        a = next(iter(remaining))
        k = 0
        while a in remaining:
            remaining.remove(a)
            a = t[a]
            k += 1
        lengths.append(k)
    return tuple(sorted(lengths))

def lift(x):
    return x | (parity(x) << 8)  # even representative with bit 9 clear

classes = {}
by_incidence = Fraction(0)
for lam in partitions(10):
    t = representative(lam)
    # Construct the matrix in basis e_i+e_8, and check its entire vector action.
    cols = [t[lift(1 << i)] & 255 for i in range(8)]
    linear = [0]
    for c in cols:
        linear += [x ^ c for x in linear]
    assert len(set(linear)) == 256
    assert all(lift(linear[x]) == t[lift(x)] for x in range(256))
    assert all(parity(lift(a) & lift(b)) == (i != j)
               for i, a in enumerate(cols) for j, b in enumerate(cols))

    # A fixed frame is a coset. Its induced ten-letter type is the
    # H-class obtained by symplectically conjugating back to the base.
    freq = Counter(restriction_type(t, f) for f in frames
                   if tuple(sorted(t[a] for a in f)) == f)
    zH = prod(k**m * factorial(m) for k, m in Counter(lam).items())
    zG = freq[lam] * zH
    assert zG > 0 and G % zG == 0
    fusion = tuple(sorted(freq))
    assert classes.setdefault(fusion, zG) == zG
    by_incidence += Fraction(len(frames) * (H // zH), sum(freq.values()))

assert set(t for fusion in classes for t in fusion) == set(partitions(10))
assert sum(map(len, classes)) == 42
covered = sum(G // z for z in classes.values())
assert covered == by_incidence
D = G - covered
by_order = defaultdict(list)
for fusion, z in classes.items():
    by_order[lcm(*fusion[0])].append(z)

print("degree, |G|, hit classes:", len(frames), G, len(classes))
print("nontrivial fusions:", [f for f in classes if len(f) > 1])
print("hit centralizer orders by element order:",
      {k: sorted(by_order[k]) for k in sorted(by_order)})
print("covered, D, delta:", covered, D, Fraction(D, G))
print("325D - 89|G|:", 325*D - 89*G)
print("missed mass apart from order 17:", Fraction(D, G) - Fraction(2, 17))
```
