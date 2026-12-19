```python
from itertools import permutations, product
import numpy as np

V = range(1, 8)
flags = [(i, j) for i in V for j in V if (i & j).bit_count() & 1]
W0 = np.zeros((7, 7), dtype=np.int16)
for h, (i, j) in enumerate(flags):
    W0[i-1, j-1] = 1 - 2*((241355904 >> h) & 1)
assert np.array_equal(W0 @ W0.T, 4*np.eye(7))

def seed(j, d):
    a = np.zeros((7, 7), dtype=np.int16)
    it = iter(d)
    for i, w in enumerate(W0[:, j-1]):
        if w:
            a[i, 0] = -w
        else:
            a[i, 0], a[i, next(it)] = 1, -1
    return a

pin = seed(1, (1, 2, 3))
grid = np.array(list(product(range(7), repeat=3)))
target = sum(1 << (4*q) for q in range(14))

# Each base-16 digit counts matches for one (shift, sign product).
# There are 14 matches total, so integer addition never carries.
def packed(a, b):
    return sum(1 << (4*((int(y)-int(x)) % 7 + 7*int(a[x] != b[y])))
               for x in np.flatnonzero(a) for y in np.flatnonzero(b))

def candidates(j):
    found = []
    tested = 0
    for p in permutations((1, 2, 3)):
        for signs in product((1, -1), repeat=3):
            a = seed(j, tuple(x*s % 7 for x, s in zip(p, signs)))
            assert np.count_nonzero(pin, axis=1) @ np.count_nonzero(a, axis=1) == 14
            tab = np.array([[packed(pin[i], np.roll(a[i], t)) for t in range(7)]
                            for i in range(7)], dtype=np.int64)
            # Fix the offset in cell 1 rather than the common double cell.
            left = tab[0, 0] + sum(tab[1+h, grid[:, h]] for h in range(3))
            right = sum(tab[4+h, grid[:, h]] for h in range(3))
            pairs = left[:, None] + right[None, :]
            tested += pairs.size
            for l, r in zip(*np.nonzero(pairs == target)):
                off = (0, *grid[l], *grid[r])
                found.append(np.stack([np.roll(a[i], off[i]) for i in range(7)]))
    assert len({a.tobytes() for a in found}) == len(found)
    print("orbit, normalized seeds tested, compatible with pin:", j, tested, len(found))
    return np.stack(found)

A, B = candidates(2), candidates(3)
def flat(x):
    return x.reshape(-1, 49)

# Recheck survivors against the pin and compare all pairs directly by
# ordinary integer dot products of the signed and unsigned mobile rows.
for X in (A, B):
    for h in range(7):
        r = np.roll(pin, h, axis=1).ravel()
        assert np.all(flat(X) @ r == 0)
        assert np.all(abs(flat(X)) @ abs(r) == 2)

signed, unsigned = [], []
for h in range(7):
    R = flat(np.roll(B, h, axis=2))
    signed.append(flat(A) @ R.T == 0)
    unsigned.append(abs(flat(A)) @ abs(R).T == 2)
signed, unsigned = np.stack(signed), np.stack(unsigned)
good = signed & unsigned
print("pairs tested:", len(A)*len(B))
print("pairs satisfying overlap two at all shifts:", int(unsigned.all(axis=0).sum()))
print("pairs satisfying orthogonality at all shifts:", int(signed.all(axis=0).sum()))
print("pair counts by number of shifts satisfying both (0 through 7):",
      np.bincount(good.sum(axis=0).ravel(), minlength=8).tolist())
```
