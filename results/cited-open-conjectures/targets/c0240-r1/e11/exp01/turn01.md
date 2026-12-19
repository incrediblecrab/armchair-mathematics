```python
from collections import Counter
from hashlib import sha256
from math import comb
from random import Random

n, d = 25, 10
G = (1 << n) - 1
V = (1 << (1 << d)) - 1

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length() - 1
        m ^= b

def rot(m, t):
    return ((m << t) & G) | (m >> (n - t))

def rank(vectors):
    piv = [0] * d
    for v in vectors:
        while v:
            j = v.bit_length() - 1
            if not piv[j]:
                piv[j] = v
                break
            v ^= piv[j]
    return sum(bool(p) for p in piv)

units = [[1 << ((a*i) % n) for i in range(n)]
         for a in range(1, n) if a % 5]
seen = bytearray(1 << n)
targets = []
all_classes = all_words = 0
m = (1 << d) - 1
while m <= G:
    if not seen[m]:
        pts = tuple(bits(m))
        orbit = set()
        for perm in units:
            q = sum(perm[i] for i in pts)
            orbit.update(rot(q, t) for t in range(n))
        for q in orbit:
            seen[q] = 1
        all_classes += 1
        all_words += len(orbit)
        hosts = {rot(m, t) for t in range(n)}
        overlap = max(((m & h).bit_count() for h in hosts if h != m), default=0)
        if overlap >= 6 or len(hosts) < n:
            targets.append((m, len(orbit), overlap, len(hosts)))
    b = m & -m
    r = m + b
    m = r | (((r ^ m) // b) >> 2)
assert all_words == comb(n, d)
del seen
print("all affine classes / labelled sets:", all_classes, all_words)
print("distinct-host overlap >= 6 (classes, labelled sets):",
      sum(k >= 6 for _, _, k, _ in targets),
      sum(w for _, w, k, _ in targets if k >= 6))
print("additional periodic controls:",
      [(list(bits(m)), k, h) for m, _, k, h in targets if k < 6], flush=True)

# A span is a 1024-bit integer whose set bits are its vectors.
coordspan = [1] * (1 << d)
for s in range(1, 1 << d):
    b = s & -s
    z = coordspan[s ^ b]
    coordspan[s] = z | (z << b)
low = [sum(1 << v for v in range(1 << d) if not v & (1 << j))
       for j in range(d)]
swaps = [tuple((1 << j, low[j]) for j in bits(x)) for x in range(1 << d)]
halves = [(1 << j, (1 << (1 << j)) - 1) for j in reversed(range(d))]

def select(mask, k):
    pos = 0
    for width, lo in halves:
        left = mask & lo
        count = left.bit_count()
        if k < count:
            mask = left
        else:
            mask >>= width
            pos += width
            k -= count
    return pos

def certificate(m, limit):
    rng = Random(26025 + m)
    hosts = sorted({rot(m, t) for t in range(n)})
    outside = list(bits(G ^ m))
    inc = {i: [j for j, h in enumerate(hosts) if h & (1 << i)] for i in outside}
    columns = [0] * n
    for j, i in enumerate(bits(m)):
        columns[i] = 1 << j
    initial = [coordspan[sum(columns[i] for i in bits(h & m))] for h in hosts]
    for attempt in range(1, limit + 1):
        spans = initial.copy()
        remaining = G ^ m
        rng.shuffle(outside)
        for i in outside:
            remaining ^= 1 << i
            forbidden = 0
            for j in inc[i]:
                forbidden |= spans[j]
            allowed = V ^ forbidden
            if not allowed:
                break
            x = select(allowed, rng.randrange(allowed.bit_count()))
            columns[i] = x
            for j in inc[i]:
                if hosts[j] & remaining:
                    z = spans[j]
                    for w, lo in swaps[x]:
                        z = ((z & lo) << w) | ((z >> w) & lo)
                    spans[j] |= z
        else:
            # Independent verification from the original translates, including repeats.
            for t in range(n):
                assert rank(columns[(i+t) % n] for i in bits(m)) == d
            return attempt, columns
    return 0, None

attempts = Counter()
by_overlap = Counter()
unresolved = []
digest = sha256()
sample = None
labelled_certified = 0
for m, orbit_size, overlap, nh in targets:
    a, cols = certificate(m, 32)
    if not a:
        unresolved.append(m)
        continue
    if overlap < 6:
        print("periodic control verified:", list(bits(m)), cols)
        continue
    attempts[a] += 1
    by_overlap[overlap] += 1
    labelled_certified += orbit_size
    digest.update(m.to_bytes(4, "little"))
    for v in cols:
        digest.update(v.to_bytes(2, "little"))
    if sample is None or a > sample[0]:
        sample = (a, list(bits(m)), cols.copy())

print("certified by maximum distinct-host overlap:", sorted(by_overlap.items()))
print("attempt histogram:", sorted(attempts.items()))
print("heavy classes / labelled sets / individual ranks verified:",
      sum(attempts.values()), labelled_certified, n * sum(attempts.values()))
print("certificate SHA256:", digest.hexdigest())
print("sample (attempt, D, columns indexed 0..24):", sample)
print("unresolved D as integer masks:", unresolved)
```
