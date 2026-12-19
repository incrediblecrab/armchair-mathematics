```python
from collections import Counter
from functools import cache
from itertools import combinations_with_replacement, product
from math import comb, prod
import shutil
import time
import numpy as np

start = time.monotonic()
p = 998244353
P = np.uint64(p)
shift = np.uint64(30)
points = (3, 9)
L = {q: [None] + [pow((1 - pow(q, j, p)) % p, -1, p)
                   for j in range(1, 30)] for q in points}
D = tuple(prod((1 - pow(q, j, p)) % p for j in range(1, 30)) % p
          for q in points)
assert all(D)
print("D29(3), D29(9):", D, flush=True)

def profiles(total, largest):
    if total == 0:
        yield ()
    else:
        for j in range(1, min(total, largest) + 1):
            for rest in profiles(total - j, j):
                yield (j,) + rest

# Parentheses are a canonical encoding: sort child encodings lexicographically.
rooted = {}
children = {}
for size in range(1, 15):
    row = []
    for profile in profiles(size - 1, size - 1):
        choices = [combinations_with_replacement(rooted[j], k)
                   for j, k in Counter(profile).items()]
        for groups in product(*choices):
            ch = tuple(sorted(x for group in groups for x in group))
            code = "(" + "".join(ch) + ")"
            assert code not in children
            children[code] = ch
            row.append(code)
    rooted[size] = sorted(row)

by_max = Counter()
nprofiles = 0
for profile in profiles(28, 14):
    nprofiles += 1
    by_max[profile[0]] += prod(comb(len(rooted[j]) + k - 1, k)
                               for j, k in Counter(profile).items())
print("rooted counts:", [len(rooted[j]) for j in range(1, 15)])
print("centroid profiles:", nprofiles, "class counts by largest limb:", sorted(by_max.items()))
print("total classes counted:", sum(by_max.values()), flush=True)
assert sum(by_max.values()) == 5469566585

def polymul(a, b):
    c = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            c[i+j] += x*y
    return [v % p for v in c]

@cache
def H(code, q):
    # F(z) = z*g(z) conditions on the root color. H(z) = L(F)-F(z).
    g = [1]
    for child in children[code]:
        g = polymul(g, H(child, q))
    return (sum(x * L[q][j+1] for j, x in enumerate(g)) % p,
            *((-x) % p for x in g))

# First bounded block: both centroid limbs have order 14 and lexicographic
# ranks 0..4095 inclusive. Its unordered pairs include the diagonal.
limbs = rooted[14][:4096]
n = len(limbs)
tables = {}
for q in points:
    h = np.array([H(t, q) for t in limbs], dtype=np.uint64)
    kernel = np.array([[L[q][1+i+j] for j in range(15)] for i in range(15)],
                      dtype=np.uint64)
    # Both dot products have only 15 terms; even unreduced they fit in uint64.
    assert 15 * (p-1)**2 < 2**64
    tables[q] = ((h @ kernel) % P, h.T.copy())
    for i, j in [(0, 0), (1, 376), (901, 4095)]:
        g = polymul(H(limbs[i], q), H(limbs[j], q))
        direct = sum(x * L[q][k+1] for k, x in enumerate(g)) % p
        assert int(tables[q][0][i] @ tables[q][1][:, j]) % p == direct

def rows():
    for s in range(0, n, 32):
        e = min(n, s+32)
        a, b = tables[3]
        keys = (((a[s:e] @ b[:, s:]) % P) << shift)
        a, b = tables[9]
        keys |= ((a[s:e] @ b[:, s:]) % P)
        for k in range(e-s):
            yield s+k, keys[k, k:]

keys = np.empty(n*(n+1)//2, dtype=np.uint64)
pos = 0
for i, row in rows():
    keys[pos:pos+len(row)] = row
    pos += len(row)
assert pos == len(keys)
keys.sort()

def tied_pairs(first_only):
    # A sorted run of length k contributes (k-d) equalities at each lag d<k.
    total = 0
    d = 1
    matches = set()
    while True:
        count = 0
        for s in range(0, len(keys)-d, 262144):
            e = min(len(keys)-d, s+262144)
            a, b = keys[s:e], keys[s+d:e+d]
            eq = ((a >> shift) == (b >> shift)) if first_only else (a == b)
            count += int(np.count_nonzero(eq))
            if not first_only and d == 1 and eq.any():
                matches.update(map(int, a[eq]))
        if not count:
            return total, matches
        total += count
        d += 1

first, _ = tied_pairs(True)
joint, matches = tied_pairs(False)
print("pooled block classes:", pos, "unordered q=3 ties:", first,
      "unordered joint ties:", joint, flush=True)
if matches:
    for i, row in rows():
        for key in matches:
            for delta in np.flatnonzero(row == np.uint64(key)):
                j = i + int(delta)
                tree = "(" + "".join(sorted((limbs[i], limbs[j]))) + ")"
                tree_id = int("1" + tree.translate(str.maketrans("()", "10")), 2)
                print("survivor:", (key >> 30, key % (1 << 30)),
                      "ranks:", (i, j), "64-bit ID:", tree_id, "tree:", tree)

print("elapsed seconds:", round(time.monotonic()-start, 2),
      "C compiler available:", bool(shutil.which("cc")),
      "free workspace GiB:", round(shutil.disk_usage(".").free / 2**30, 1))
```
