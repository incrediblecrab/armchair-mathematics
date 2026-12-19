```python
from itertools import product
from collections import Counter
import base64, zlib
import numpy as np

encoded = "c-rmP+YUf53;<C5n|-^l6vU&r%*N~-53(%LHPV)GNXxY+9qdQMdcV1!YkU4(DKmd)*<3zRus+Ym?=^pDx_=C1=lgMdAg6vp{X*CCdvE>s`j3}SAb$Y9(0}9Q_~s7))R}*AVO@Lvn$LCLzwa*q|Nk}mv;GeN00000&zk_Q&;vg"
raw = zlib.decompress(base64.b85decode(encoded))
masks = list(map(int, np.flatnonzero(np.unpackbits(
    np.frombuffer(raw, dtype=np.uint8), bitorder="little"))))
assert len(raw) == 16384 and len(masks) == 94

V = [x + (0,) for x in product(range(3), repeat=4)]
index = {x: i for i, x in enumerate(V)}
def vid(x):
    return index[tuple((a - x[-1]) % 3 for a in x)]

rot = [vid(x[1:] + x[:1]) for x in V]
orbits, seen = [], set()
for i in range(81):
    if i not in seen:
        orbit, j = [], i
        while j not in seen:
            orbit.append(j)
            seen.add(j)
            j = rot[j]
        assert j == i
        orbits.append(orbit)

# Independent adjacency test directly on cosets: a difference can be shifted
# to weight one iff four entries of that difference have the same value.
def adjacent(x, y):
    diff = [(a - b) % 3 for a, b in zip(x, y)]
    return max(diff.count(i) for i in range(3)) == 4

def game(nb, k):
    n = len(nb)
    assert n <= 32
    full = np.uint32((1 << n) - 1)
    bits = np.array([1 << r for r in range(n)], dtype=np.uint32)
    closed = np.array([sum(1 << s for s in row) for row in nb], dtype=np.uint32)
    shape = (n,) * k
    occupied = np.zeros(shape, dtype=np.uint32)
    for axis in range(k):
        sh = [1] * k
        sh[axis] = n
        occupied |= bits.reshape(sh)

    # W[C] contains robber locations winning for the cops with the cops
    # to move. Start with collisions alone; one iteration is one cop turn.
    W = occupied.copy()
    turns, first_win = 0, None
    while True:
        if first_win is None and np.any(W == full):
            first_win = turns
        if np.all(W == full):
            return first_win, turns, 0

        # D is the placement after the cops move. Capture is immediate on
        # collision; otherwise every legal robber reply must be in W[D].
        T = occupied.copy()
        for b, h in zip(bits, closed):
            T |= ((W & h) == h).astype(np.uint32) * b

        # Existentially quantify each cop's move in turn, without moving
        # the robber between cops. All closed neighborhoods include passing.
        for axis in range(k):
            a = np.moveaxis(T, axis, 0)
            out = np.empty_like(a)
            for p, choices in enumerate(nb):
                out[p] = np.bitwise_or.reduce(a[choices], axis=0)
            T = np.moveaxis(out, 0, axis)
        assert np.all((T & W) == W)
        if np.array_equal(T, W):
            losing_states = sum(int((W & b == 0).sum()) for b in bits)
            return first_win, turns, losing_states
        W = T
        turns += 1

rows = []
for m in masks:
    vertices = sorted(v for j, o in enumerate(orbits) if (m >> j) & 1 for v in o)
    n = len(vertices)
    nb = [[j for j, w in enumerate(vertices) if v == w or adjacent(V[v], V[w])]
          for v in vertices]
    delta = min(map(len, nb)) - 1
    rows.append((m, n, delta, nb))
rows.sort(key=lambda t: (-t[2], -t[1], t[0]))

cop_hist, four_hist, order_cops = Counter(), Counter(), Counter()
certs = []
for m, n, delta, nb in rows:
    four = game(nb, 4)
    c = 5 if four[0] is None else 4  # 5 here means "at least 5".
    for k in (1, 2, 3):
        if game(nb, k)[0] is not None:
            c = k
            break
    cop_hist[c] += 1
    four_hist[four] += 1
    order_cops[n, c] += 1
    certs.append((m, n, delta, c, four))
print("cop number (5 means >=5):", sorted(cop_hist.items()))
print("(order,c):", sorted(order_cops.items()))
print("four cops (optimal initial turns, fixed-point depth, evasion states):",
      sorted(four_hist.items(), key=str))
print("first mask of maximum cop number:", next(row for row in certs if row[3] == max(cop_hist)))
print("four-cop evasion candidates:", [row for row in certs if row[-1][0] is None])
```
