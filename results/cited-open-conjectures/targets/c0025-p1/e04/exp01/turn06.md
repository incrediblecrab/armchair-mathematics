```python
from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import lcm
import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import connected_components

# Sp6(2): reconstruct both sides of the matching from matrices. For each
# ambient representative x, C_G(x)-orbits on the fixed cosets correspond
# to H-classes over x, with H-centralizer |C_G(x)| / orbit length.
S = 1451520
target = Fraction(89, 325)
e = np.arange(64, dtype=np.uint8)
def swap(v):
    return ((v & 21) << 1) | ((v & 42) >> 1)
B = np.array([[(swap(v) & w).bit_count() % 2 for w in range(64)]
              for v in range(64)], dtype=np.uint8)
units = [1 << i for i in range(6)]
tv = units + [5, 20]
gens = [e ^ (B[v] * v) for v in tv]

# Enumerate all ordered symplectic bases, with the three hyperbolic pairs
# in consecutive columns. Use the packed bases as exact matrix identifiers.
A = np.empty((1, 0), dtype=np.uint8)
for k in range(6):
    chunks = []
    want = B[units[k], units[:k]]
    for v in range(1, 64):
        good = A[np.all(B[v, A] == want, axis=1)]
        if len(good):
            chunks.append(np.column_stack((good, np.full(len(good), v, np.uint8))))
    A = np.concatenate(chunks)
del chunks, good
assert len(A) == S

def pack(A):
    out = np.zeros(len(A), dtype=np.uint64)
    for i in range(A.shape[1]):
        out |= A[:, i].astype(np.uint64) << (6*i)
    return out

codes = pack(A)
assert np.all(codes[:-1] < codes[1:])
def image(M, v):
    out = np.zeros(len(M), dtype=np.uint8)
    for i in range(6):
        if int(v) & (1 << i):
            out ^= M[:, i]
    return out

edges = np.empty((S, len(tv)), dtype=np.int32)
for k, (v, t) in enumerate(zip(tv, gens)):
    Y = A.copy()
    Y[:, B[v, units].astype(bool)] ^= image(A, v)[:, None]
    keys = pack(t[Y])
    j = np.searchsorted(codes, keys)
    assert np.array_equal(codes[j], keys)
    edges[:, k] = j
del Y, keys, j
graph = csr_matrix((np.ones(edges.size, dtype=np.uint8), edges.ravel(),
                    np.arange(0, edges.size+1, len(tv), dtype=np.int32)),
                   shape=(S, S))
nc, cls = connected_components(graph, directed=True, connection="strong")
_, reps, sizes = np.unique(cls, return_index=True, return_counts=True)
del graph, edges, cls
assert sum(map(int, sizes)) == S
print("Sp6(2) matrices, conjugacy classes:", S, nc, flush=True)

def span(*basis):
    out = [0]
    for v in basis:
        out += [x ^ v for x in out]
    return sorted(out[1:])

# Each object is a set of pieces, each piece an unordered set of at most
# seven nonzero vectors. Encoding does not identify merely isomorphic objects.
def encode(z):
    z = np.sort(z, axis=2)
    a = np.zeros(z.shape[:2], dtype=np.uint64)
    for j in range(z.shape[2]):
        a = (a << 6) | z[:, :, j]
    return np.sort(a, axis=1)

def domain(seed, degree):
    seed = np.array(seed, dtype=np.uint8)
    objects = [seed]
    ids = {encode(seed[None])[0].tobytes(): 0}
    for obj in objects:
        for t in gens:
            y = t[obj]
            key = encode(y[None])[0].tobytes()
            if key not in ids:
                ids[key] = len(objects)
                objects.append(y)
        assert len(objects) <= degree
    assert len(objects) == degree
    dom = np.stack(objects)
    return dom, ids, encode(dom)

def uv(v):
    return tuple(sum(((v >> (2*i+j)) & 1) << i for i in range(3)) for j in (0,1))
def join(a, b):
    return sum((((a >> i) & 1) + 2*((b >> i) & 1)) << (2*i) for i in range(3))
def dot(a, b):
    return (a & b).bit_count() % 2
def cross(a, b):
    return sum(((((a >> ((i+1)%3)) & (b >> ((i+2)%3))) ^
                 ((a >> ((i+2)%3)) & (b >> ((i+1)%3)))) & 1) << i
               for i in range(3))

# Singular lifts to trace-zero split octonions in Zorn coordinates.
# The G2(2) hexagon consists of the totally singular lines with zero product.
def zero_product(v, w):
    u, y = uv(v)
    t, z = uv(w)
    a, b = dot(u, y), dot(t, z)
    return (a*b == dot(u,z) == dot(y,t)
            and not ((a*t) ^ (b*u) ^ cross(y,z))
            and not ((b*y) ^ (a*z) ^ cross(u,t)))

iso2 = sorted({tuple(span(a,b)) for a,b in combinations(range(1,64),2) if not B[a,b]})
hexagon = [s for s in iso2 if zero_product(s[0],s[1])]
assert (len(iso2), len(hexagon)) == (315, 63)

# Desarguesian spread from F8 = F2[t]/(t^3+t+1). The two triples
# of binary coordinates are in trace-dual bases.
def mult(a,b):
    v = 0
    while b:
        if b & 1:
            v ^= a
        a <<= 1
        if a & 8:
            a ^= 11
        b >>= 1
    return v
def trace(a):
    b = mult(a,a)
    c = a ^ b ^ mult(b,b)
    assert c in (0,1)
    return c
spread = [[join(0,u) for u in range(1,8)]]
for s in range(8):
    spread.append([join(u,sum(trace(mult(mult(s,u),1<<j)) << j for j in range(3)))
                   for u in range(1,8)])
assert {v for plane in spread for v in plane} == set(range(1,64))

seeds = [
    ("O6-(2)", [[v] for v in range(1,64) if dot(*uv(v)) == dot(v,3)], 28),
    ("O6+(2)", [[v] for v in range(1,64) if not dot(*uv(v))], 36),
    ("vector", [[1]], 63),
    ("G2(2) hexagon", hexagon, 120),
    ("Lagrangian", [span(1,4,16)], 135),
    ("isotropic plane", [span(1,4)], 315),
    ("nondegenerate plane", [span(1,2)], 336),
    ("L2(8):3 spread", spread, 960)]
domains = [domain(seed, degree) for _,seed,degree in seeds]
hrows = [[] for _ in seeds]
missing = [Counter() for _ in seeds]
burnside = [0]*len(seeds)
grows = []

for ri, sz0 in zip(reps, sizes):
    sz = int(sz0)
    cg = S//sz
    M = A[ri:ri+1]
    x = np.array([image(M,v)[0] for v in range(64)], dtype=np.uint8)
    y, m = x, 1
    while not np.array_equal(y,e):
        y, m = x[y], m+1
        assert m <= 32
    grows.append((m,cg))
    if m == 1:
        assert sz == 1
        for h, (_,_,degree) in enumerate(seeds):
            hrows[h].append((1, S//degree))
            burnside[h] += degree
        continue

    C = A
    for j,v in enumerate(M[0]):
        C = C[image(C,v) == x[C[:,j]]]
    assert len(C) == cg  # Certifies a full G-class, not just a generator orbit.
    perm = np.column_stack([image(C,v) for v in range(64)])
    for h,(dom,ids,keys) in enumerate(domains):
        fixed = set(map(int,np.flatnonzero(np.all(encode(x[dom]) == keys,axis=1))))
        burnside[h] += len(fixed)*sz
        if not fixed:
            missing[h][m,cg] += 1
        while fixed:
            i = min(fixed)
            orbitkeys = encode(perm[:,dom[i]])
            raw = np.ascontiguousarray(orbitkeys).view(
                np.dtype((np.void,orbitkeys.shape[1]*8))).ravel()
            orb = {ids[k.tobytes()] for k in np.unique(raw)}
            assert i in orb and orb <= fixed and cg % len(orb) == 0
            hrows[h].append((m,cg//len(orb)))
            fixed -= orb

def matching(rows):
    edges = [[j for j,(mh,ch) in enumerate(rows) if mh==mg and cg%ch==0]
             for mg,cg in grows]
    owner = {}
    def augment(i,seen):
        for j in edges[i]:
            if j not in seen:
                seen.add(j)
                if j not in owner or augment(owner[j],seen):
                    owner[j] = i
                    return True
        return False
    return sum((Fraction(1,grows[i][1])
                for i in sorted(range(len(grows)),key=lambda i:grows[i][1])
                if not augment(i,set())),Fraction())

for h,(label,_,degree) in enumerate(seeds):
    hs = S//degree
    assert burnside[h] == S and sum(hs//c for _,c in hrows[h]) == hs
    lo = matching(hrows[h])
    exact = sum((Fraction(k,c) for (m,c),k in missing[h].items()),Fraction())
    assert lo <= exact
    print(label, "index",degree,"H-classes",len(hrows[h]),"matching",lo,
          "exact",exact,"D",exact*S,
          "matching survivor" if lo<target else "excluded by matching",
          "VIOLATION" if exact<target else "no violation")
    print("  missing (order,centralizer,multiplicity):",
          sorted((*key,k) for key,k in missing[h].items()))
```
