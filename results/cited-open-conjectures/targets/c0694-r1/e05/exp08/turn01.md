```python
from itertools import combinations
from fractions import Fraction
from random import Random

def mul(a, b):
    v = 0
    while b:
        if b & 1:
            v ^= a
        a = (a << 1) ^ (0x43 if a & 32 else 0)
        b >>= 1
    return v

M = [[mul(a, b) for b in range(64)] for a in range(64)]
inv = [None] + [M[a].index(1) for a in range(1, 64)]
powers = [[x, M[x][x], M[M[x][x]][x]] for x in range(64)]
T = list(combinations(range(64), 2))
deletions = list(combinations(range(30), 3))

# A column records the change in all three raw moments and in permutation parity.
def column(x, y, a, b):
    return (1 << 18) | sum(
        M[powers[x][k] ^ powers[y][k]][a ^ b] << (6*k) for k in range(3)
    )

def surviving_rank(cols, i, j, k):
    basis = [0]*19
    r = 0
    for h, v in enumerate(cols):
        if h == i or h == j or h == k:
            continue
        while v:
            b = v.bit_length()-1
            if basis[b]:
                v ^= basis[b]
            else:
                basis[b] = v
                r += 1
                break
    return r

rng = Random(64)
for trial in range(1, 1001):
    X = list(range(3, 64))
    Y = X.copy()
    rng.shuffle(X)
    rng.shuffle(Y)
    pairs = list(zip(X[:60:2], X[1:60:2]))
    cols = [column(x, y, Y[2*h], Y[2*h+1]) for h, (x, y) in enumerate(pairs)]
    if all(surviving_rank(cols, *d) == 19 for d in deletions):
        break
else:
    raise RuntimeError("no robust switch family in trial budget")

print("seed, trial, deletion triples, minimum surviving rank:", 64, trial, len(deletions), 19)
print("X =", bytes(X).hex())
print("Y =", bytes(Y).hex())

# For each c start with p(0)=0, p(1)=1, p(2)=c. Toggle 29 disjoint
# position pairs and take the odd half. Disable the pair whose output
# was changed when placing c at 2, so every active column is unchanged.
total = [0]*64
for c in range(2, 64):
    p = list(range(64))
    for x, y in zip(X, Y):
        p[x] = 2 if y == c else y
    p[2] = c
    assert sorted(p) == list(range(64))
    off = Y.index(c)//2 if c in Y[:60] else 0
    switch = {}
    for h, (x, y) in enumerate(pairs):
        if h != off:
            assert column(x, y, p[x], p[y]) == cols[h]
            switch[x] = switch[y] = h

    per_signature = [0]*64
    for i, j in T:
        touched = sorted({switch[v] for v in (i, j) if v in switch})
        # Conditional on touched switches, normalization is fixed. Each
        # remaining switch has its original raw-moment and parity column.
        # Rank 19 gives this many odd extensions for EACH normalized triple.
        copies = 1 << (29 - len(touched) - 19)
        for mask in range(1 << len(touched)):
            flips = [pairs[h] for b, h in enumerate(touched) if mask >> b & 1]
            for x, y in flips:
                p[x], p[y] = p[y], p[x]
            p[i], p[j] = p[j], p[i]
            mark = M[p[2] ^ p[0]][inv[p[1] ^ p[0]]]
            per_signature[mark] += copies
            p[i], p[j] = p[j], p[i]
            for x, y in flips:
                p[x], p[y] = p[y], p[x]

    # Independent mark-count check: swaps internal to the 61 unmarked
    # positions, swaps crossing to a mark, then swaps between two marks.
    hist = [0, 0] + [3]*62
    hist[c] = 61*60//2
    for mark in (c ^ 1, inv[c], M[c][inv[c ^ 1]]):
        hist[mark] += 1
    assert per_signature == [h*(1 << 10) for h in hist]
    total = [a+b for a, b in zip(total, per_signature)]

rows = 62*(1 << 28)
assert total[:2] == [0, 0] and len(set(total[2:])) == 1
m = total[2]
assert m * 62 * 64**3 == rows * len(T)
print("normalized odd rows:", rows)
print("distinct admissible table indices:", 62*64**3)
print("multiplicity of EVERY index in the summed exact-one rows:", m)
print("required number of true table entries:", Fraction(rows, m))
print("integer obstruction (row count mod multiplicity):", rows % m)
```
