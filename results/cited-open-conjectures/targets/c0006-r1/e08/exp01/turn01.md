```python
from itertools import combinations, permutations
from functools import cache
from hashlib import sha256
import numpy as np

# Labels 0..4 are A_i, 5..9 are B_i, and 10 is Z.
red_pairs = set()
for i in range(5):
    for x, y in [(i, (i+1) % 5), (5+i, (i-1) % 5),
                 (5+i, (i+1) % 5), (5+i, 10)]:
        red_pairs.add(tuple(sorted((x, y))))
blue = np.array([tuple(sorted((x, y))) not in red_pairs
                 for x in range(11) for y in range(11)], dtype=np.uint8)

orders = []
for a_slots in combinations(range(10), 5):
    for bs in permutations(range(5, 10)):
        a, b = iter(range(5)), iter(bs)
        orders.append([next(a) if s in a_slots else next(b) for s in range(10)])
blocks = np.array(orders, dtype=np.uint8)
n = len(blocks)
assert n == 30240
sizes = 2 + (blocks < 5).astype(np.uint8)
gaps = np.zeros((n, 11), dtype=np.int16)
np.cumsum(sizes, axis=1, out=gaps[:, 1:])
base = np.repeat(blocks.ravel(), sizes.ravel()).reshape(n, 25)
base = np.column_stack((base, np.full(n, 10, dtype=np.uint8)))
ids = np.arange(n)
pos = np.arange(30, dtype=np.int16)[:, None]

def insert(g2, g3):
    (g, a), (h, b) = sorted(((g2, 2), (g3, 3)))
    u, v = gaps[:, g], gaps[:, h] + a
    in_z = ((u <= pos) & (pos < u+a)) | ((v <= pos) & (pos < v+b))
    src = pos - a*(pos >= u+a) - b*(pos >= v+b)
    return np.ascontiguousarray(base[ids, np.where(in_z, 25, src)])

def longest(w):
    # L(i,j): blue outer edge i,j, next move replaces i.
    # R(i,j): same edge, next move replaces j.
    # col[j] stores max R(h,j) over i<h<j; row stores max L(i,h)
    # over i<h<j. Initial 1 allows stopping at the current blue edge.
    col = np.ones_like(w)
    best = np.ones(n, dtype=np.uint8)
    for i in range(28, -1, -1):
        row = np.ones(n, dtype=np.uint8)
        offset = 11*w[i]
        for j in range(i+1, 30):
            edge = blue[offset + w[j]]
            L = (col[j]+1)*edge
            R = (row+1)*edge
            np.maximum(col[j], R, out=col[j])
            np.maximum(row, L, out=row)
        np.maximum(best, row, out=best)
    return best

hist = np.zeros((2, 31), dtype=np.int64)
digest = sha256()
minimum = 31
for g2 in range(11):
    for g3 in range(11):
        w = insert(g2, g3)
        lengths = longest(w)
        hist[int(g2 != g3)] += np.bincount(lengths, minlength=31)
        digest.update(lengths.tobytes())
        idx = int(lengths.argmin())
        if int(lengths[idx]) < minimum:
            minimum = int(lengths[idx])
            record = (g2, g3, blocks[idx].tolist(), w[:, idx].tolist())
assert hist.sum() == 3659040
for name, h in zip(("coincident", "split", "all"), [*hist, hist.sum(axis=0)]):
    print(name, {i:int(x) for i,x in enumerate(h) if x})
print("SHA256 of one uint8 length per order:", digest.hexdigest())
g2, g3, order, word = record
label = lambda x: "Z" if x == 10 else ("A" if x < 5 else "B") + str(x % 5)
print("minimum", minimum, "base", [label(x) for x in order],
      "gaps (size-2,size-3), numbered 0..10:", (g2,g3))
print("expanded minimizing word:", " ".join(map(label, word)))

# Independent scalar check on the minimizer: count embeddings by exact length,
# with edge colours recomputed arithmetically rather than from the lookup table.
def is_red(i, j):
    x,y = sorted((word[i],word[j]))
    if y == 10:
        return 5 <= x < 10
    return x < 5 and (y-x) % 5 in (1,4)

triangles = sum(is_red(i,j) and is_red(i,k) and is_red(j,k)
                for i,j,k in combinations(range(30),3))
print("red MC3:", triangles, "of", 4060)
assert triangles == 0

@cache
def ways(i,j,move_low,more):
    if is_red(i,j) or more > j-i-1:
        return 0
    if more == 0:
        return 1
    if move_low:
        return sum(ways(h,j,False,more-1) for h in range(i+1,j))
    return sum(ways(i,h,True,more-1) for h in range(i+1,j))

def copies(r):
    return sum(ways(i,j,True,r-2) for i,j in combinations(range(30),2))

counts = {r:copies(r) for r in sorted({13,minimum,minimum+1})}
print("blue ordered AP counts on minimizer:", counts)
assert counts[minimum] > 0 and counts[minimum+1] == 0
assert (counts[13] == 0) == (minimum < 13)

i,j = next((i,j) for i,j in combinations(range(30),2)
           if ways(i,j,True,minimum-2))
path = [i,j]
low = True
for more in range(minimum-2,0,-1):
    for h in range(i+1,j):
        a,b = (h,j) if low else (i,h)
        if ways(a,b,not low,more-1):
            path.append(h)
            i,j,low = a,b,not low
            break
s = sorted(path)
assert path == [s[t//2] if t%2 == 0 else s[-1-t//2] for t in range(len(s))]
assert all(not is_red(a,b) for a,b in zip(path,path[1:]))
print("longest blue AP traversal on minimizer (1-based):", [x+1 for x in path])
```
