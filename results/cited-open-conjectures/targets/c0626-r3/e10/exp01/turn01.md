```python
from itertools import permutations, combinations_with_replacement
from collections import Counter
import base64, json, os, tempfile, time, zlib

start = time.monotonic()
V = range(25)
FULL = (1 << 25) - 1
def add(x, y):
    return (x % 5 + y % 5) % 5 + 5 * ((x // 5 + y // 5) % 5)
def mul(k, x):
    return k * (x % 5) % 5 + 5 * (k * (x // 5) % 5)

# Three lookup tables translate a 25-bit sumset by one group element.
tables = []
for p in V:
    parts = []
    for lo, hi in ((0, 8), (8, 16), (16, 25)):
        t = [0]
        for x in range(lo, hi):
            bit = 1 << add(x, p)
            t += [a | bit for a in t]
        parts.append(t)
    tables.append(parts)
def push(d, p):
    a, b, c = tables[p]
    return [1] + [v | a[u & 255] | b[(u >> 8) & 255] | c[u >> 16]
                  for v, u in zip(d[1:], d)]
def layers(S):
    d = [1] + [0] * 10
    for p in S:
        d = push(d, p)
    return d
def viable(d, n):
    # A full j-layer stays full at length 8 after fixing 8-j new indices.
    return not (d[10] & 1) and FULL not in d[max(0, n-8):9]

line_misses = sum(not (layers(P)[10] & 1)
                  for P in combinations_with_replacement(range(5), 16))
print("collinear 10-misses among 4845:", line_misses, flush=True)
assert line_misses == 0

# inv[a,b,c] takes an ordered affine frame to 0,1,5.
inv = {}
for a in V:
    for u in range(1, 25):
        for v in range(1, 25):
            if ((u % 5)*(v // 5) - (u // 5)*(v % 5)) % 5 == 0:
                continue
            row = [0] * 25
            for i in V:
                row[add(a, add(mul(i % 5, u), mul(i // 5, v)))] = 1 << i
            inv[a, add(a,u), add(a,v)] = row
assert len(inv) == 12000

solutions = []
hist = Counter()
labelled = 0
def multiplicities(S, stab, d):
    global labelled
    m = len(S)
    w = [1] * m
    def dfs(lo, n, d):
        global labelled
        if n == 16:
            W = tuple(w)
            images = {tuple(W[j] for j in perm) for perm in stab}
            if W != min(images):
                return
            P = bytes(p for p, k in zip(S, W) for _ in range(k))
            H = FULL ^ d[8]
            assert H and not d[10] & 1
            solutions.append(P)
            hist[H.bit_count()] += 1
            labelled += 12000 * len(images) // len(stab)
            return
        for i in range(lo, m):
            if w[i] == 9:
                continue
            e = push(d, S[i])
            if viable(e, n+1):
                w[i] += 1
                dfs(i, n+1, e)
                w[i] -= 1
    dfs(0, m, d)

front = {(0,1,5)}
for n in range(3, 17):
    seen = set()
    nxt = set()
    active = 0
    before = len(solutions)
    for S in sorted(front):
        mask = sum(1 << x for x in S)
        if mask in seen:
            continue
        d = layers(S)
        if not viable(d, n):
            continue
        stab = []
        for frame in permutations(S, 3):
            r = inv.get(frame)
            if r is None:
                continue
            im = sum(r[x] for x in S)
            seen.add(im)
            if im == mask:
                stab.append(tuple(S.index(r[x].bit_length()-1) for x in S))
        assert stab
        active += 1
        multiplicities(S, stab, d)
        if n < 16:
            for x in V:
                if not (mask >> x) & 1:
                    nxt.add(tuple(sorted((*S, x))))
    print("support size / viable support orbits / final P orbits:",
          n, active, len(solutions)-before, flush=True)
    front = nxt
    if not front:
        break

data = b"".join(sorted(solutions))
packed = zlib.compress(data, 9)
with tempfile.NamedTemporaryFile(prefix="egz5-pairs-", suffix=".z", delete=False) as f:
    f.write(packed)
    path = f.name
print("P orbits:", len(solutions), "labelled:", labelled,
      "hole-size histogram (orbits):", sorted(hist.items()))
print("packed file:", path, "bytes:", len(packed), "seconds:", round(time.monotonic()-start, 2))
if len(packed) <= 5000:
    print("packed base85:", base64.b85encode(packed).decode())
```
