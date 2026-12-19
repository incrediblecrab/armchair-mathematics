```python
from itertools import combinations, permutations
from collections import Counter
from math import comb
from time import monotonic

# Six-bit site labels, with bit 0 the e_1 coordinate.
frame = (0, 1, 2, 4, 8, 16, 32)
extra = sorted(set(range(64)) - set(frame))
odd = [(x << 1) | (1 ^ (x.bit_count() & 1)) for x in range(64)]
maps = []
for p in permutations(range(7)):
    images = [0] * 128
    for v in range(1, 128):
        b = v & -v
        images[v] = images[v ^ b] | (1 << p[b.bit_length()-1])
    maps.append(tuple(images[v] >> 1 for v in odd))
todo = set(combinations(extra, 3))
reps = []
while todo:
    h = min(todo)
    orbit = {tuple(sorted((p[h[0]], p[h[1]], p[h[2]]))) for p in maps}
    reps.append((h, len(orbit)))
    todo.difference_update(orbit)
assert sum(n for _, n in reps) == comb(57, 3)
print("heavy triple orbits", len(reps), flush=True)

FULL = (1 << 64) - 1
swaps = [sum(1 << x for x in range(64) if not (x & (1 << j))) for j in range(6)]
steps = [[(1 << j, swaps[j]) for j in range(6) if x & (1 << j)] for x in range(64)]
def shift(v, x):
    if v == FULL or not v:
        return v
    for s, m in steps[x]:
        v = ((v & m) << s) | ((v >> s) & m)
    return v

def extend(d, x):
    return (1,) + tuple(d[t] | shift(d[t-1], x) for t in range(1, 8))

def full_layers(d, n):
    return sum(1 << t for t in range(n+1) if d[min(t, n-t)] == FULL)

def xor(seq):
    a = 0
    for x in seq:
        a ^= x
    return a

def search(h):
    H = frame + h
    pool = sorted(set(extra) - set(h))
    # In the halved problem heavy sites have capacity 3, light sites 2.
    # An odd-count mask A must have even size and XOR zero. We then need
    # t=12-|A|/2 doubled sites; only the odd light sites are unavailable.
    # A full t-sum layer absorbs every possible mod-four carry of A.
    eligible_t = [[0]*64 for _ in range(5)]
    for w in range(11):
        for a in combinations(H, w):
            y = xor(a)
            for j in range(w % 2, 5, 2):
                eligible_t[j][y] |= 1 << (12-(w+j)//2)
    d = (1,) + (0,)*7
    for y in H:
        d = extend(d, y)
    ds = {(): d}
    layers = {(): full_layers(d, 10)}
    hx = xor(H)
    survivors = [int(not (layers[()] & eligible_t[0][0]))]
    bad = [()] if survivors[0] else []
    for depth in range(1, 5):
        new = []
        prev = set(bad)
        for prefix in bad:
            for y in pool:
                if prefix and y <= prefix[-1]:
                    continue
                L = prefix + (y,)
                if any(L[:i]+L[i+1:] not in prev for i in range(len(prefix))):
                    continue
                n = 10 + depth
                d = extend(ds[prefix], y)
                lx = xor(L)
                # With A empty, twelve doubled sites suffice iff their
                # complement of size n-12 has XOR equal to the total XOR.
                if n >= 12 and ((d[n-12] >> (hx ^ lx)) & 1):
                    continue
                f = full_layers(d, n)
                if f & eligible_t[0][0]:
                    continue
                found = False
                for m in range(depth):
                    for E in combinations(L, m):
                        if layers[E] & eligible_t[depth-m][lx ^ xor(E)]:
                            found = True
                            break
                    if found:
                        break
                if found:
                    continue
                ds[L] = d
                layers[L] = f
                new.append(L)
        bad = new
        survivors.append(len(bad))
    return survivors, bad[:2]

total = [0]*5
unweighted = [0]*5
remaining = []
start = monotonic()
for i, (h, mult) in enumerate(reps, 1):
    counts, examples = search(h)
    for j, v in enumerate(counts):
        total[j] += mult*v
        unweighted[j] += v
    if counts[-1]:
        remaining.append((h, mult, counts[-1], examples))
    if monotonic()-start > 235:
        break
print("processed orbits", i, "/", len(reps))
print("labelled supports not excluded at depths 0..4:", total)
print("unweighted survivors:", unweighted)
print("residual examples (heavy triple, orbit size, residual count, light examples):", remaining[:16])
print("total labelled 90-term parity configurations if complete:", comb(57,3)*comb(54,4))
```
