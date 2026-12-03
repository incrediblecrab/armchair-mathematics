```python
from itertools import permutations, combinations, combinations_with_replacement
from collections import Counter
import numpy as np

def even(p):
    return sum(a > b for a, b in combinations(p, 2)) % 2 == 0

G = [p for p in permutations(range(5)) if even(p)]
idx = {p: i for i, p in enumerate(G)}
M = [[idx[tuple(p[t] for t in q)] for q in G] for p in G]
I = [row.index(0) for row in M]
h = idx[(1, 2, 0, 3, 4)]
FULL = (1 << 60) - 1
def bits(x):
    while x:
        b = x & -x
        yield b.bit_length() - 1
        x ^= b

pairs = sorted({tuple(sorted({i, I[i]})) for i in range(1, 60)})
vbit = {v: 1 << j for j, pair in enumerate(pairs) for v in pair}
orbits = []
unused = set(range(1, 60))
while unused:
    x = min(unused)
    o = set()
    for _ in range(3):
        o.update((x, I[x]))
        x = M[h][M[x][I[h]]]
    orbits.append(sorted(o))
    unused -= o
assert len(pairs) == 37 and len(orbits) == 13
rows = [[sum(1 << M[v][a] for a in o) for v in range(60)] for o in orbits]

def connected(A):
    seen = todo = 1
    while todo:
        b = todo & -todo
        todo ^= b
        new = A[b.bit_length()-1] & ~seen
        todo |= new
        seen |= new
    return seen == FULL

def dom3(N):
    for i in range(1, 59):
        missing = FULL & ~(N[0] | N[i])
        if any(missing & ~N[j] == 0 for j in range(i+1, 60)):
            return True
    return False

def rooted(A, N, k, existence=False):
    def go(v, allowed, length):
        choices = A[v] & allowed
        if length == k-1:
            return choices.bit_count()
        rest = allowed & ~N[v]
        total = 0
        for w in bits(choices):
            n = go(w, rest, length+1)
            if existence and n:
                return 1
            total += n
        return total
    return go(0, FULL ^ 1, 1)

triples = np.array(list(combinations_with_replacement(range(60), 3))).T
def game(N):
    n = np.asarray(N, dtype=np.uint64)
    safe = np.uint64(FULL) ^ (n[:,None,None] | n[None,:,None] | n[None,None,:])
    steps = [list(bits(b)) for b in N]
    lookup = np.zeros((8, 256), dtype=np.uint64)
    for k in range(8):
        for x in range(1, 256):
            i = 8*k + (x & -x).bit_length()-1
            lookup[k,x] = lookup[k,x & (x-1)] | (n[i] if i < 60 else np.uint64(0))
    def stats(s):
        masks = s[tuple(triples)].tolist()
        return sum(x.bit_count() for x in masks), sum(x != 0 for x in masks)
    history = [stats(safe)]
    while True:
        reply = np.zeros_like(safe)
        for k in range(8):
            reply |= lookup[k, ((safe >> (8*k)) & 255).astype(np.uint8)]
        for axis in range(3):
            src = np.moveaxis(reply, axis, 0)
            dst = np.empty_like(src)
            for i, dest in enumerate(steps):
                dst[i] = np.bitwise_and.reduce(src[dest], axis=0)
            reply = np.moveaxis(dst, 0, axis)
        nxt = safe & reply
        if np.array_equal(nxt, safe):
            return history, dict(sorted(Counter(int(x).bit_count() for x in safe[tuple(triples)]).items()))
        history.append(stats(nxt))
        safe = nxt

A = [0]*60
prev = 0
summary = Counter()
samples = []
for t in range(1 << len(orbits)):
    gray = t ^ (t >> 1)
    if t:
        row = rows[(gray ^ prev).bit_length()-1]
        A = [x ^ y for x, y in zip(A, row)]
    prev = gray
    if not connected(A):
        summary["disconnected"] += 1
        continue
    N = [x | 1 << i for i, x in enumerate(A)]
    if dom3(N):
        summary["dominating triple"] += 1
        continue
    if rooted(A, N, 7, True):
        summary["no dominating triple, contains P7"] += 1
        continue
    count = rooted(A, N, 6)
    mask = 0
    for v in bits(A[0]):
        mask |= vbit[v]
    samples.append((hex(mask), A[0].bit_count(), count))
    if not count:
        hist, starts = game(N)
        print("P6-free: S indices", list(bits(A[0])), "history (safe states, nonempty triples)", hist,
              "fixed point histogram", starts, flush=True)
print("classification", dict(summary), "survivors", len(samples))
print("(37-bit inverse-pair mask, degree, oriented P6s starting at identity)")
print(sorted(samples))
```
