```python
from itertools import product
from collections import Counter
import base64, zlib
import numpy as np

V = [x + (0,) for x in product(range(3), repeat=4)]
idx = {x: i for i, x in enumerate(V)}
def vertex(x):
    return idx[tuple((a - x[-1]) % 3 for a in x)]

A = []
rot = []
for x in V:
    neighbors = set()
    for j in range(5):
        for s in (-1, 1):
            y = list(x)
            y[j] += s
            neighbors.add(vertex(y))
    A.append(sum(1 << v for v in neighbors))
    rot.append(vertex(x[1:] + x[:1]))
assert all(a.bit_count() == 10 and not (a >> v & 1) for v, a in enumerate(A))
assert all((A[v] >> w & 1) == (A[w] >> v & 1) for v in range(81) for w in range(81))

orbits = []
ob = [0] * 81
for v in range(81):
    if ob[v]:
        continue
    orbit = []
    w = v
    while not ob[w]:
        ob[w] = 1 << len(orbits)
        orbit.append(w)
        w = rot[w]
    assert w == v
    orbits.append(orbit)
assert sorted(map(len, orbits)) == [1] + [5] * 16
assert all(A[rot[v]] == sum(1 << rot[w] for w in range(81) if A[v] >> w & 1)
           for v in range(81))

size = 1 << len(orbits)
bad = np.zeros(size, dtype=np.bool_)
closed = [a | (1 << v) for v, a in enumerate(A)]
def paths(v, banned, support, left):
    choices = A[v] & ~banned
    count = 0
    if left == 1:
        count = choices.bit_count()
        while choices:
            bit = choices & -choices
            choices ^= bit
            bad[support | ob[bit.bit_length() - 1]] = True
        return count
    new_banned = banned | closed[v]
    while choices:
        bit = choices & -choices
        choices ^= bit
        w = bit.bit_length() - 1
        count += paths(w, new_banned, support | ob[w], left - 1)
    return count

# Rotation preserves support, so enumerate from just one start per orbit.
oriented = sum(len(o) * paths(o[0], 0, ob[o[0]], 6) for o in orbits)
assert oriented % 2 == 0
print("unoriented host P7s:", oriented // 2, "distinct orbit supports:", int(bad.sum()))
for j in range(len(orbits)):
    halves = bad.reshape(-1, 2, 1 << j)
    halves[:, 1, :] |= halves[:, 0, :]
print("P7-free masks, including empty:", int((~bad).sum()))

om = [sum(1 << w for w in o) for o in orbits]
def bits(x):
    while x:
        b = x & -x
        yield b.bit_length() - 1
        x ^= b

hist = Counter()
survivors = []
for m in map(int, np.flatnonzero(~bad)):
    if not m:
        continue
    js = list(bits(m))
    S = sum(om[j] for j in js)
    reached = frontier = S & -S
    while frontier:
        nb = 0
        for v in bits(frontier):
            nb |= A[v]
        frontier = nb & S & ~reached
        reached |= frontier
    if reached != S:
        continue
    d = min((A[orbits[j][0]] & S).bit_count() for j in js)
    hist[S.bit_count(), d] += 1
    survivors.append((m, S.bit_count(), d))

dmax = max(d for _, _, d in survivors)
print("connected survivors:", len(survivors), "maximum minimum degree:", dmax)
print("(order, minimum degree): count", sorted(hist.items()))
print("first extremal (mask,order,delta):", next(t for t in survivors if t[2] == dmax))
print("orbit representatives:", [V[o[0]] for o in orbits])
# Compact exact input for the full-game calculation in a fresh interpreter.
keep = np.zeros(size, dtype=np.uint8)
keep[[m for m, _, _ in survivors]] = 1
print("connected P7-free mask bitmap (packbits little, zlib, base85):",
      base64.b85encode(zlib.compress(np.packbits(keep, bitorder="little").tobytes(), 9)).decode())
```
