```python
import itertools
from functools import lru_cache
import numpy as np

I = np.int32
v3 = 1 << np.arange(3, dtype=I)
v9 = 1 << np.arange(9, dtype=I)
V = ((np.arange(8)[:, None] & v3) != 0).astype(I)
M = ((np.arange(512)[:, None] & v9) != 0).astype(I).reshape(512, 3, 3)
image = ((V @ M.transpose(0, 2, 1)) & 1) @ v3
wt = [i.bit_count() for i in range(8)]
ALL = (1 << 512) - 1

perms = list(itertools.permutations(range(3)))
action = np.array([
    M[:, r, :][:, :, c].reshape(512, 9) @ v9
    for r in perms for c in perms
])
group = tuple(range(36))

@lru_cache(None)
def representatives(stab):
    return sum(1 << h for h in range(512)
               if all(h <= action[g, h] for g in stab))

def stabilizer(stab, h):
    return tuple(g for g in stab if action[g, h] == h)

def indices(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit

# allow[p][m] keeps exactly those H for which H(p) is NOT in mask m.
allow = []
for p in range(8):
    fibers = [sum(1 << h for h in range(512) if image[h, p] == u)
              for u in range(8)]
    allow.append([ALL ^ sum(fibers[u] for u in range(8) if mask >> u & 1)
                  for mask in range(256)])
shift = [[sum(1 << (u ^ c) for u in range(8) if mask >> u & 1)
          for mask in range(256)] for c in range(8)]

@lru_cache(None)
def hit_table(P):
    tab = np.zeros((8, 8), dtype=np.uint8)
    for m, t, u in itertools.product(range(8), repeat=3):
        if any(m + wt[w] + wt[t ^ u ^ int(image[P, w])] in (2, 6)
               for w in range(8)):
            tab[m, t] |= 1 << u
    return tab

@lru_cache(None)
def grid(q):
    return np.indices((q, q), dtype=I).reshape(2, -1)

def make_sieve(A, q):
    # For q -> 2q, all possible low digits satisfy one linear length
    # congruence. An odd coefficient determines one digit uniquely.
    s = 1 - A.sum(axis=0)
    j = next(i for i in range(3) if s[i] & 1)
    k, l = [i for i in range(3) if i != j]
    inv = pow(int(s[j]), -1, q)
    Z = np.empty((q*q, 3), dtype=I)
    Z[:, k], Z[:, l] = grid(q)
    base = -s[k]*Z[:, k] - s[l]*Z[:, l]
    tab = hit_table(int((A.ravel() & 1) @ v9))
    asum = int(A.sum())

    def summary(mask):
        # Singleton bits: f, d=sum(e_i)+f, M(f), M(d).
        d, D = (mask >> 1) & 1, (mask >> 3) & 1
        n = mask.bit_count()
        Z[:, j] = ((base + 3*d + D*asum - n)*inv) & (q-1)
        raw = -(Z + D) @ A.T - d
        low = raw & (q-1)
        length = Z.sum(axis=1) + low.sum(axis=1) + n
        assert np.all((length & (q-1)) == 0)
        t = ((raw // q) & 1) @ v3
        p = ((Z + D) & 1) @ v3
        out = np.zeros(8, dtype=np.uint8)
        np.bitwise_or.at(out, p, tab[length // q, t])
        return list(map(int, out))
    return summary

def surviving_H(summary, b, c, mask):
    live = ALL
    for p, hits in enumerate(summary):
        if hits and ((wt[p & b] + mask.bit_count()) & 1) == 0:
            live &= allow[p][shift[c if wt[(mask >> 2) & 3] & 1 else 0][hits]]
    return live

parents = []
for P in indices(representatives(group)):
    if len(set(image[P])) != 8:
        continue
    A = M[P]
    lengths = V.sum(axis=1) + ((-V @ A.T) & 1).sum(axis=1)
    if not np.any((lengths == 2) | (lengths == 6)):
        parents.append((A, stabilizer(group, P)))

# Cross-check the compressed sieve against direct count-vector enumeration
# for all 16 singleton masks on deterministic lifts to exponent four.
A = parents[0][0]
summary = make_sieve(A, 2)
Y = np.indices((4, 4, 4), dtype=I).reshape(3, -1).T
for mask in range(16):
    bins = summary(mask)
    d, D = (mask >> 1) & 1, (mask >> 3) & 1
    for h, b, c in [(0, 0, 0), (91, 6, 3), (327, 5, 7), (511, 2, 1)]:
        long = A + 2*M[h]
        offset = 2*(wt[(mask >> 2) & 3] & 1)*V[c]
        X = (-(Y + D) @ long.T - d - offset) & 3
        lengths = X.sum(axis=1) + Y.sum(axis=1) + mask.bit_count()
        short = ((Y + D) @ V[b] + mask.bit_count()) & 1
        direct = np.any(((lengths == 4) | (lengths == 12)) & (short == 0))
        assert bool(direct) == (not ((surviving_H(bins, b, c, mask) >> h) & 1))

for q in (2, 4, 8, 16, 32):
    count = sum(36 // len(st) for A, st in parents)
    print("modulus, exceptional orbits, labelled blocks:", q, len(parents), count,
          flush=True)
    if q == 32:
        assert count == 73728
        break
    children = []
    for A, st in parents:
        bins = make_sieve(A, q)(0)
        live = surviving_H(bins, 0, 0, 0) & representatives(st)
        for h in indices(live):
            children.append((A + q*M[h], stabilizer(st, h)))
    parents = children

order = sorted(range(16), key=lambda mask: (mask.bit_count(), mask))
totals = [0]*16
pure_long = 0
examples = []
for A, st in parents:
    mult = 36 // len(st)
    summary = make_sieve(A, 32)
    live = [[ALL]*8 for _ in range(8)]
    for stage, mask in enumerate(order):
        bins = summary(mask)
        if stage == 0:
            pure_long += mult*surviving_H(bins, 0, 0, 0).bit_count()
        remaining = 0
        for b in range(8):
            for c in range(8):
                if live[b][c]:
                    live[b][c] &= surviving_H(bins, b, c, mask)
                    remaining += live[b][c].bit_count()
        totals[stage] += mult*remaining
        if not remaining:
            break
    if remaining and len(examples) < 3:
        for b, c in itertools.product(range(8), repeat=2):
            if live[b][c] and len(examples) < 3:
                h = next(indices(live[b][c]))
                examples.append(((A + 32*M[h]).tolist(), V[b].tolist(), V[c].tolist()))

print("exceptional completions before sieve:", count*512*8*8)
print("long blocks avoiding both lengths before short-coordinate constraint:", pure_long)
print("singleton mask, labelled (A,b,c) still missing both lengths:")
for mask, total in zip(order, totals):
    print(mask, total)
print("apparent misses (A rows, b, c):", examples)
```
