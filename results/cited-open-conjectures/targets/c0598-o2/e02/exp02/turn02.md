```python
from itertools import combinations_with_replacement, product
from collections import Counter
import hashlib
import numpy as np

D = {0, 1, 3, 9}
N = 26
U = (1 << N) - 1
def bits(m):
    while m:
        t = m & -m
        yield t.bit_length() - 1
        m ^= t

base = [0] * N
for i in range(13):
    for j in range(13):
        if (i - j) % 13 in D:
            base[i] |= 1 << (13 + j)
            base[13 + j] |= 1 << i

def graph(a, b):
    adj = base.copy()
    for v in bits(a | (b << 13)):
        for w in bits(base[v]):
            adj[w] |= base[v] ^ (1 << w)
    return adj

def paths(adj, k):
    def dfs(v, avail, depth):
        choices = adj[v] & avail
        if depth == k - 1:
            return choices.bit_count()
        nxt = avail & ~(adj[v] | (1 << v))
        return sum(dfs(w, nxt, depth + 1) for w in bits(choices))
    ordered = sum(dfs(v, U ^ (1 << v), 1) for v in range(N))
    assert ordered % 2 == 0
    return ordered // 2

def dilation_table(closed, offset):
    table = [0] * 8192
    for m in range(1, 8192):
        t = m & -m
        table[m] = table[m ^ t] | closed[offset + t.bit_length() - 1]
    return np.array(table, dtype=np.uint32)

def solve(adj, k):
    closed = [adj[v] | (1 << v) for v in range(N)]
    moves = [list(bits(m)) for m in closed]
    lo, hi = (dilation_table(closed, offset) for offset in (0, 13))
    safe = np.full((N,) * k, U, dtype=np.uint32)
    for axis in range(k):
        shape = [1] * k
        shape[axis] = N
        safe &= np.array([U ^ m for m in closed], dtype=np.uint32).reshape(shape)

    horizon = 1
    while True:
        empty = np.flatnonzero(safe == 0)
        if empty.size:
            cops = tuple(int(i) for i in np.unravel_index(int(empty[0]), safe.shape))
            return ("C", horizon, cops)

        # For each destination cop tuple, robber vertices with a safe reply.
        reply = lo[safe & 8191] | hi[safe >> 13]
        good = reply
        # Universal quantification over the simultaneous moves of all k cops.
        for axis in range(k):
            src = np.moveaxis(good, axis, 0)
            dst = np.empty_like(src)
            for v, mv in enumerate(moves):
                dst[v] = np.bitwise_and.reduce(src[mv], axis=0)
            good = np.moveaxis(dst, 0, axis)
        nxt = safe & good
        if np.array_equal(nxt, safe):
            # Independently check fixed-point closure on unordered cop placements.
            records = []
            for c in combinations_with_replacement(range(N), k):
                s = int(safe[c])
                assert s and all(not (s & closed[v]) for v in c)
                for d in product(*(moves[v] for v in c)):
                    assert not (s & ~int(reply[d]))
                records.append(s)
            digest = hashlib.sha256(np.array(records, dtype="<u4").tobytes()).hexdigest()
            return ("R", horizon - 1, sum(s.bit_count() for s in records),
                    min(s.bit_count() for s in records), digest)
        safe = nxt
        horizon += 1

survivors = [(0,4095), (0,8191), (1,3054), (1,3055), (1,3071),
             (1,4095), (1,8191), (1917,2048), (1919,2048), (2047,2048),
             (4095,0), (4095,8), (8191,0), (8191,1)]
dense = [(8190,8190), (8190,8191), (8191,8190), (8191,8191)]

print("C = minimum guaranteed capture horizon in cop turns, optimal initial placement")
print("R = strict deletion rounds to fixed point, unordered safe-state count, "
      "minimum safe starts per placement, SHA256 of lexicographic <u4 safe masks")
control = solve(base, 3)
assert control[0] == "R" and paths(base, 6) == 2808
print("unfilled, three cops:", control, flush=True)

counts = Counter()
for a, b in survivors + dense:
    adj = graph(a, b)
    p5, p6 = paths(adj, 5), paths(adj, 6)
    assert p6 == 0
    results = [solve(adj, k) for k in (1, 2, 3)]
    cn = next((k for k, r in enumerate(results, 1) if r[0] == "C"), ">3")
    assert (results[2][:2] == ("C", 1)) == ((a,b) in dense)
    counts[cn] += 1
    print((a,b), "P5,P6:", (p5,p6), "cop number:", cn, "games:", results, flush=True)
print("cop numbers over all P6-free orbits:", dict(counts))
```
