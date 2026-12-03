```python
from itertools import combinations, permutations
from collections import Counter, defaultdict
from functools import cache
import numpy as np

# Base labels: root, then for each expanded vertex a, its three ports
# facing respectively the root and the other two expanded vertices in order.
ports = [(-1, -1)] + [(a, b) for a in range(3) for b in (-1, 0, 1, 2) if a != b]
B = {(0, 1), (0, 4), (0, 7), (2, 5), (3, 8), (6, 9)}
for i in (1, 4, 7):
    B.update(combinations(range(i, i + 3), 2))
cross = set(combinations(range(10), 2)) - B

# p[c] is the minimum labeled PM count at occupancy c in the unique
# minimal repair (1,1,1): select a nonedge whenever c_i=2.
shape = (4,) * 10
p = np.zeros(shape, dtype=np.int64)
p[(0,) * 10] = 1
for i in reversed(range(10)):
    for a in (1, 2, 3):
        for j in range(i + 1, 10):
            if (i, j) not in cross:
                continue
            for b in (1, 2, 3):
                dst = [0] * i + [a] + [slice(None)] * (9-i)
                dst[j] = b
                src = dst.copy()
                src[i], src[j] = a-1, b-1
                p[tuple(dst)] += b * p[tuple(src)]
for i in range(10):
    v = p.reshape(4**i, 4, 4**(9-i))
    v[:, 3, :] += v[:, 1, :]
p = p.ravel()
stride = np.array([4**(9-i) for i in range(10)])
idx = np.arange(4**10)
size = sum((idx // s) % 4 for s in stride)
ix = idx[size == 14]
digits = (ix[:, None] // stride) % 4
assert len(ix) == 112035 and p[ix].min() == 62

# Vertex 3*i+s is local label s in fiber i; the sole internal edge is 0--1.
edges = {(3*i, 3*i+1) for i in range(10)}
edges.update((3*i+s, 3*j+t) for i,j in cross for s in range(3) for t in range(3))
adj = [0] * 30
for x,y in edges:
    adj[x] |= 1 << y
    adj[y] |= 1 << x

perms = []
for pi in permutations(range(3)):
    f = {-1:-1, **dict(enumerate(pi))}
    perms.append([ports.index((f[a], f[b])) for a,b in ports])

def representative(e):
    x,y = e
    i,s = divmod(x,3)
    j,t = divmod(y,3)
    if i == j:
        a = min(pi[i] for pi in perms)
        return 3*a, 3*a+1
    return min(tuple(sorted((3*pi[i] + (2 if s == 2 else 0),
                             3*pi[j] + (2 if t == 2 else 0)))) for pi in perms)

orbits = Counter(map(representative, edges))
assert len(edges) == 280 and all(e in edges for e in orbits)

def deletion_min(e):
    x,y = e
    i,s = divmod(x,3)
    j,t = divmod(y,3)
    if i == j:
        sel = digits[:,i] >= 2
        q = ix[sel]
        avoid = p[q].copy()
        full = digits[sel,i] == 3
        avoid[full] -= p[q[full] - 2*stride[i]]
    else:
        sel = (digits[:,i] > 0) & (digits[:,j] > 0)
        q = ix[sel]
        r = q - stride[i] - stride[j]
        avoid = p[q] - p[r]
        # Removing a selected isolate from a full endpoint fiber leaves
        # its internal edge. Expand the PM count over these extra edges.
        A = (digits[sel,i] == 3) & (s == 2)
        D = (digits[sel,j] == 3) & (t == 2)
        avoid[A] -= p[r[A] - 2*stride[i]]
        avoid[D] -= p[r[D] - 2*stride[j]]
        both = A & D
        avoid[both] -= p[r[both] - 2*(stride[i]+stride[j])]
    # All other fibers can simultaneously minimize avoiding matchings by
    # taking a nonedge at size two; adding an induced edge cannot hurt.
    a = int(avoid.argmin())
    assert avoid[a] >= 0
    c = (q[a] // stride) % 4
    local = [list(((), (0,), (0,2), (0,1,2))[v]) for v in c]
    if i == j and c[i] == 2:
        local[i] = [0,1]
    if i != j:
        for h,z in ((i,s),(j,t)):
            if c[h] == 1:
                local[h] = [z]
    S = sum(1 << (3*h+z) for h,U in enumerate(local) for z in U)
    assert S.bit_count() == 14 and all(S >> z & 1 for z in e)
    return int(avoid[a]), S

@cache
def pm(mask):
    if not mask:
        return 1
    bit = mask & -mask
    rem = mask ^ bit
    nbs = rem & adj[bit.bit_length()-1]
    total = 0
    while nbs:
        b = nbs & -nbs
        total += pm(rem ^ b)
        nbs ^= b
    return total

def matching(mask):
    out = []
    while mask:
        b = mask & -mask
        x = b.bit_length()-1
        mask ^= b
        nbs = mask & adj[x]
        while nbs:
            d = nbs & -nbs
            if pm(mask ^ d):
                out.append((x, d.bit_length()-1))
                mask ^= d
                break
            nbs ^= d
        else:
            raise AssertionError("exterior unmatchable")
    return out

hist = Counter()
forced = []
print("edge representative, multiplicity, minimum avoiding PM count on 14-sets containing edge")
for e,mult in sorted(orbits.items()):
    low,S = deletion_min(e)
    x,y = e
    before = pm(S)
    through = pm(S ^ (1<<x) ^ (1<<y))
    assert before > 0 and before - through == low
    hist[low] += mult
    print(e, mult, low)
    if low == 0:
        forced.append((e, [z for z in range(30) if S>>z & 1],
                       before, matching(((1<<30)-1) ^ S)))
print("labeled-edge histogram (minimum avoiding PMs: multiplicity):", sorted(hist.items()))
print("forced edges:", hist[0], "dispensable edges:", 280-hist[0])
print("forced orbit certificates (edge, 14-set, PM count, exterior 8-matching):")
for row in forced:
    print(row)
```
