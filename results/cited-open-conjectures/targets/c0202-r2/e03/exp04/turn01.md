```python
from itertools import product
from collections import Counter
from functools import cache
import numpy as np

L, n, k = 17, 59, 20
N, mask = 1 << k, (1 << n) - 1
A, B = "0" + "1" * (L - 1), "01"

def gray(r):
    return r ^ (r >> 1)

def rank(x):
    for shift in (1, 2, 4, 8, 16, 32):
        x ^= x >> shift
    return x

def rotations(x):
    for _ in range(n):
        yield x
        x = ((x << 1) & mask) | (x >> (n - 1))

def canonical(x):
    return min(map(rank, rotations(x)))

# Enumerate the three-even-gap necklaces; independently check all 59 rotations.
out = set()
all_three = set()
for i in range(5):
    for j in range(5 - i):
        for d in product((B, "11"), repeat=4):
            slots = (d[:i], d[i:i+j], d[i+j:])
            blocks = [A + "".join(slot) for slot in slots]
            r = min(rank(int("".join(blocks[h:] + blocks[:h]), 2)) for h in range(3))
            assert r == canonical(int("".join(blocks), 2))
            all_three.add(r)
            if any(not slot or slot[0] == B for slot in slots):
                out.add(r)

# The one-even-gap ranks have prefix pi(AB), then k digits 1 or 2 in base 4.
prefix = rank(int(A + B, 2))
def cube(j):
    r = prefix
    for bit in reversed(range(k)):
        r = (r << 2) | (1 + ((j >> bit) & 1))
    return r

def cube_count_below(r):
    v = r - (prefix << (2*k))
    if v < 0:
        return 0
    if v >= 1 << (2*k):
        return N
    count = 0
    for bit in reversed(range(k)):
        d = (v >> (2*bit)) & 3
        if d == 0:
            return count
        if d == 3:
            return count + (2 << bit)
        count += (d - 1) << bit
    return count

O = sorted(out)
edges = set()
groups = Counter()
for h, r in enumerate(O):
    j = cube_count_below(r)
    groups[j] += 1
    left, right = O[max(0, h-1):h], O[h+1:h+2]
    if j:
        left.append(cube(j-1))
    if j < N:
        right.append(cube(j))
    if left:
        edges.add((max(left), r))
    if right:
        edges.add((r, min(right)))

# Independent full-order certificate: count necklaces whose every rotation
# has rank >= t. A forbidden factor is a Gray prefix witnessing rank < t.
@cache
def H(t):
    if t == 0:
        return ((1 << n) - 2) // n + 2
    if t == 1 << n:
        return 0
    bits = f"{t:0{n}b}"
    w = f"{gray(t):0{n}b}"
    ones = [i for i, b in enumerate(bits) if b == "1"]
    forbidden = tuple(w[:i] + str(1 - int(w[i])) for i in ones)
    states = [w[:i] for i in range(ones[-1] + 1)]
    idx = {s: i for i, s in enumerate(states)}
    M = np.zeros((len(states), len(states)), dtype=np.int64)
    for i, s in enumerate(states):
        for b in "01":
            u = s + b
            if u.endswith(forbidden):
                continue
            while u not in idx:
                u = u[1:]
            M[i, idx[u]] += 1
    words = int(np.linalg.matrix_power(M, n).trace())
    constants = int(rank(mask) >= t)
    assert words >= constants and (words - constants) % n == 0
    return (words - constants) // n + constants

first, last = min(O[0], cube(0)), max(O[-1], cube(N-1))
print("three-gap before filter, retained, below/above first cube word:",
      len(all_three), len(O), groups[0], len(O) - groups[0])
print("cube insertion indices and multiplicities:", sorted(groups.items()))
print("stratum first, last, H(first), H(last+1), count:",
      first, last, H(first), H(last+1), H(first)-H(last+1))
assert H(first) - H(last+1) == N + len(O)

def last_true(lo, hi, predicate):
    assert predicate(lo) and not predicate(hi)
    while hi - lo > 1:
        m = (lo + hi) // 2
        if predicate(m):
            lo = m
        else:
            hi = m
    return lo

prev = last_true(0, first, lambda t: H(t) > H(first))
succ = last_true(last+1, 1 << n, lambda t: H(t) == H(last+1))
boundary = {(prev, first), (last, succ)}
types, distances = Counter(), Counter()
for r, s in sorted(edges | boundary):
    assert r < s and canonical(gray(r)) == r and canonical(gray(s)) == s
    assert H(r+1) == H(s), ("intervening necklace", r, s, H(r+1), H(s))
    dist = (gray(r) ^ gray(s)).bit_count()
    if (r, s) in edges:
        types[("O" if r in out else "C") + ("O" if s in out else "C")] += 1
        distances[dist] += 1
    if dist != 1:
        cyclic = min((gray(r) ^ y).bit_count() for y in rotations(gray(s)))
        print("FAIL first words:", r, s, f"{gray(r):059b}", f"{gray(s):059b}",
              "first distance, cyclic distance, H(r+1)=H(s):", dist, cyclic, H(s))

def certificate(edge):
    r, s = edge
    bit = (r ^ s).bit_length() - 1
    c = (s >> bit) << bit
    return (r, s, s-r, gray(r)^gray(s), c-1-r, s-c, H(s))

print("incident edges by type:", sorted(types.items()), "distance histogram:", sorted(distances.items()))
print("untouched cube edges:", N + len(O) - 1 - len(edges))
print("records: (r,s,s-r,Gray XOR,left offset,right offset,H(r+1)=H(s))")
print("largest incident gap:", certificate(max(edges, key=lambda e: (e[1]-e[0], e))))
mixed = [e for e in edges if (e[0] in out) != (e[1] in out)]
print("largest mixed gap:", certificate(max(mixed, key=lambda e: (e[1]-e[0], e))))
print("incoming/outgoing:", [certificate(e) for e in sorted(boundary)])
```
