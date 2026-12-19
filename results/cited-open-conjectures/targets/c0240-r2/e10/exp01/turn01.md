```python
from itertools import combinations
from math import gcd

n = 35
units = [u for u in range(n) if gcd(u, n) == 1]

def mul(x, y):
    p = 0
    while y:
        if y & 1:
            p ^= x
        y >>= 1
        x <<= 1
        if x & 16:
            x ^= 0b10011
    return p

M = [[mul(x, y) for y in range(16)] for x in range(16)]
a = [1]
for _ in range(14):
    a.append(M[2][a[-1]])
assert len(set(a)) == 15 and M[2][a[-1]] == 1
inv = [0] + [M[x].index(1) for x in range(1, 16)]
w = [a[3*k] for k in range(5)]

def span(cols):
    s = {0}
    for v in cols:
        s |= {x ^ v for x in s}
    return s

def columns(z):
    return [M[w[i % 5]][z[i % 7]] for i in range(n)]

def verify(B, z):
    v = columns(z)
    return all(len(span(v[(i+t) % n] for i in B)) == 16 for t in range(n))

target = (0, 2, 15, 21)
seed = tuple(a[5*e] for e in (0, 1, 2, 1, 2, 0, 2))
v = columns(seed)
assert verify(target, seed)
print("Target z:", seed, "normalized columns in offset order (0,21,15,2):",
      [tuple(M[inv[v[t]]][v[t+i]] for i in (0, 21, 15, 2)) for t in range(7)],
      flush=True)

# Enumerate all affine classes, so the search does not depend on a prior flag screen.
seen, reps = set(), []
for tail in combinations(range(1, n), 3):
    B = (0,) + tail
    if B in seen:
        continue
    reps.append(B)
    seen.update(tuple(sorted(u*(i-j) % n for i in B)) for j in B for u in units)
assert len(reps) == 76 and len(seen) == 5984

def search(B):
    # Every nonempty subset of translated columns must have nonzero XOR.
    # Group each resulting field-linear inequation by its last variable;
    # after normalizing its coefficient to 1 it forbids exactly one value.
    forbidden = [set() for _ in range(7)]
    for t in range(7):
        for mask in range(1, 16):
            row = [0]*7
            for k, i in enumerate(B):
                if mask >> k & 1:
                    row[(t+i) % 7] ^= w[(t+i) % 5]
            indices = [j for j in range(7) if row[j]]
            if not indices:
                return None
            if len(indices) == 1:
                continue
            j = indices[-1]
            forbidden[j].add(tuple((i, M[inv[row[j]]][row[i]]) for i in indices[:-1]))
    z = [1]*7
    def dfs(j):
        if j == 7:
            return tuple(z)
        allowed = 0xfffe
        for terms in forbidden[j]:
            x = 0
            for i, c in terms:
                x ^= M[c][z[i]]
            allowed &= ~(1 << x)
            if not allowed:
                return None
        while allowed:
            bit = allowed & -allowed
            allowed ^= bit
            z[j] = bit.bit_length()-1
            sol = dfs(j+1)
            if sol is not None:
                return sol
        return None
    return dfs(1)

def encode(z):
    return ''.join(format(x, 'x') for x in z)

sols, failed = [], []
for k, B in enumerate(reps):
    z = search(B)
    if z is None:
        failed.append((k, B))
    else:
        assert z[0] == 1 and verify(B, z)
    sols.append(z)
print("Canonical-order certificates (one hex digit per z_j; '-' = exhausted):")
print(' '.join(encode(z) if z else '-' for z in sols))
print("Scalar successes:", len(reps)-len(failed), "/", len(reps), "failures:", failed, flush=True)

# Compress the certificates for replay: a multiplier may be chosen separately
# for each class. Only an explicitly verified success contributes to coverage.
bases = {sum(1 << x for x in Q) for Q in combinations(range(1,16), 4) if len(span(Q)) == 16}
assert len(bases) == 840
patterns = [[tuple(sorted({(u*i) % n for i in B})) for u in units] for B in reps]
def coverage(z):
    bits = [1 << x for x in columns(z)]*2
    def passes(P):
        i,j,k,l = P
        return all((bits[t+i] | bits[t+j] | bits[t+k] | bits[t+l]) in bases for t in range(7))
    return {r: next(u for u,P in zip(units,row) if passes(P))
            for r,row in enumerate(patterns) if any(passes(P) for P in row)}

covers = {z: coverage(z) for z in {seed, *(z for z in sols if z)}}
left = set(range(len(reps)))
while left:
    z = min(covers, key=lambda s: (-len(left.intersection(covers[s])), s))
    hit = sorted(left.intersection(covers[z]))
    if not hit:
        break
    for r in hit:
        assert verify(tuple(covers[z][r]*i % n for i in reps[r]), z)
    print("Compressed certificate:", encode(z), "new classes:", len(hit),
          "cumulative:", len(reps)-len(left)+len(hit))
    left.difference_update(hit)
print("Not covered after affine transport:", [(i,reps[i]) for i in sorted(left)])
```
