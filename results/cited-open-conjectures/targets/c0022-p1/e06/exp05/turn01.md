```python
from collections import Counter
from itertools import combinations
import numpy as np

# Bit i represents the coefficient of X^i.
P = (1 << 11) | (1 << 2) | 1
E, a = [], 1
for _ in range(2047):
    E.append(a)
    a <<= 1
    if a & 2048:
        a ^= P
assert a == 1 and len(set(E)) == 2047
L = {a: i for i, a in enumerate(E)}

def mul(a, b):
    return E[(L[a] + L[b]) % 2047] if a and b else 0

def power(a, n):
    return E[(L[a] * n) % 2047] if a else 0

def rank(vectors):
    basis = {}
    for v in vectors:
        while v:
            i = v.bit_length() - 1
            if i not in basis:
                basis[i] = v
                break
            v ^= basis[i]
    return len(basis)

H = E[::89]
assert len(H) == 23 and all(power(h, 256) == power(h, 3) for h in H)
pairs = list(combinations(H, 2))
assert len({h ^ g for h, g in pairs}) == len(pairs)
comm = Counter()
for h, g in pairs:
    z_hg = mul(h, power(g, 2)) ^ power(g, 256)
    z_gh = mul(g, power(h, 2)) ^ power(h, 256)
    c = power(h ^ g, 3)
    assert z_hg ^ z_gh == c
    comm[c] += 1
print("ranks (projected steps, central commutators):",
      rank((h << 1) | 1 for h in H), rank(comm))
print("distinct nonzero commutators:", len(comm))

# Multiplication by t^3 adds an arbitrary multiple of 89 to the exponent;
# Frobenius doubles the exponent modulo 89.
todo = set(range(89))
reps = []
while todo:
    r = min(todo)
    orbit, s = set(), r
    while s not in orbit:
        orbit.add(s)
        s = 2*s % 89
    todo -= orbit
    lines = {E[s + 89*j] for s in orbit for j in range(23)}
    killed = len(lines.intersection(comm))
    assert killed in (0, len(lines))
    reps.append((r, len(lines), bool(killed)))
assert sum(n for _, n, _ in reps) == 2047
print("orbits (representative exponent, size, kills commutator):", reps)

def unpack(v):
    v = int(v)
    return (v >> 12, (v >> 11) & 1, v & 2047)

# Index xp = 2*x+p. Right multiplication by (h,1,0) XORs this
# central increment into z, with its quotient representative taken below.
volt = np.array([
    [mul(xp >> 1, power(h, 2)) ^ ((xp & 1) * power(h, 256))
     for xp in range(4096)] for h in H
], dtype=np.int32)

def test(r, killed):
    lam = E[r] if r is not None else 0
    label = "full" if r is None else f"r={r},lambda={lam}"
    # min(z,z^lam) clears the pivot bit of the line, so it is F2-linear.
    delta = np.minimum(volt, volt ^ lam)
    for j, h in enumerate(H):
        delta[j] |= (h << 12) | 2048

    if killed:
        counts = Counter(unpack(((h << 12) | 2048) ^ int(delta[j, 2*h+1]))
                         for h in H for j, g in enumerate(H) if h != g)
        hist = sorted(Counter(counts.values()).items())
        examples = [(k, min(v for v in counts if counts[v] == k)) for k, _ in hist]
        assert len(hist) > 1
        print(label, "first failure depth 2; sizes", [1, 23, len(counts)],
              "backward histogram", hist, "witnesses (count,vertex)", examples, flush=True)
        return

    seen = np.zeros(1 << 23, dtype=bool)
    cnt = np.zeros(1 << 23, dtype=np.uint8)
    front = np.array([0], dtype=np.int32)
    seen[0] = True
    sizes, cs = [1], []
    while True:
        cnt.fill(0)
        xp = front >> 11
        for row in delta:
            # Each individual step is a bijection, so no repeated indices.
            cnt[front ^ row[xp]] += 1
        nz = np.flatnonzero(cnt)
        front = nz[~seen[nz]].astype(np.int32)
        if not len(front):
            print(label, "COMPLETE; connected vertices", sum(sizes),
                  "expected", (1 << 23) // (2 if lam else 1),
                  "sizes", sizes, "b", [23] + [23-c for c in cs[:-1]], "c", cs)
            return
        seen[front] = True
        sizes.append(len(front))
        backward = cnt[front]
        ks, ns = np.unique(backward, return_counts=True)
        if len(ks) > 1:
            hist = [(int(k), int(n)) for k, n in zip(ks, ns)]
            examples = [(int(k), unpack(front[np.flatnonzero(backward == k)[0]]))
                        for k in ks]
            print(label, "first failure depth", len(sizes)-1, "sizes", sizes,
                  "backward histogram", hist, "witnesses (count,vertex)", examples, flush=True)
            return
        cs.append(int(ks[0]))

test(None, False)
for r, _, killed in reps:
    test(r, killed)
```
