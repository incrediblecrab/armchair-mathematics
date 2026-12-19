```python
from itertools import combinations, permutations, product
from functools import cache
import numpy as np

V = range(16)
edges = list(combinations(V, 2))
eid = {e: i for i, e in enumerate(edges)}

# Vertex 8*b+x represents (b,x); multiply x by T modulo T^3+T+1.
g = [(v & 8) | (((v & 7) << 1) ^ (11 if v & 4 else 0)) for v in V]

def canonical(t):
    i = t.index(min(t))
    u = t[i:] + t[:i]
    return min(u, (u[0], u[3], u[2], u[1]))

planes, plane_cycles, cycles, dirs, arcs, emask = [], [], [], [], [], []
for a, b, c, d in combinations(V, 4):
    if a ^ b ^ c ^ d:
        continue
    planes.append(sum(1 << x for x in (a, b, c, d)))
    ids = []
    for p in permutations((b, c, d)):
        t = (a,) + p
        if t != canonical(t):
            continue
        uv = list(zip(t, t[1:] + t[:1]))
        ar = [(eid[tuple(sorted((u, v)))], int(u > v)) for u, v in uv]
        ids.append(len(cycles))
        cycles.append(t)
        dirs.append(sum(1 << h for h in {u ^ v for u, v in uv}))
        arcs.append(ar)
        emask.append(sum(1 << e for e, _ in ar))
    plane_cycles.append(ids)
assert (len(planes), len(cycles)) == (140, 420)

through = [[i for i, p in enumerate(planes) if (p >> v) & 1] for v in V]
def partitions(left, chosen=()):
    if not left:
        yield chosen
        return
    v = (left & -left).bit_length() - 1
    for i in through[v]:
        if left & planes[i] == planes[i]:
            yield from partitions(left ^ planes[i], chosen + (i,))

factors = set()
npart = nusable = 0
for part in partitions(65535):
    npart += 1
    used = False
    for f in product(*(plane_cycles[i] for i in part)):
        if (dirs[f[0]] | dirs[f[1]] | dirs[f[2]] | dirs[f[3]]).bit_count() == 8:
            factors.add(tuple(sorted(f)))
            used = True
    nusable += used

cid = {t: i for i, t in enumerate(cycles)}
gc = [cid[canonical(tuple(g[x] for x in t))] for t in cycles]
def rotate(f):
    return tuple(sorted(gc[i] for i in f))

support = {f: sum(emask[c] for c in f) for f in factors}
seen, orbits = set(), []
for seed in sorted(factors):
    if seed in seen:
        continue
    o = [seed]
    for _ in range(6):
        o.append(rotate(o[-1]))
    assert rotate(o[-1]) == seed and len(set(o)) == 7 and set(o) <= factors
    seen.update(o)
    if all((support[seed] & support[f]).bit_count() == 2 for f in o[1:]):
        assert len({c for f in o for c in f}) == 28
        orbits.append(o)
assert seen == factors
print("partitions, usable partitions, factors, orbits, internally compatible orbits:",
      npart, nusable, len(factors), len(seen)//7, len(orbits), flush=True)

# Normalize pencil signs: + at the smaller endpoint, - at the larger,
# + in the distinguished column. Pencil-factor equations then say to
# orient each square cyclically. Bit c+1 reverses its canonical orientation.
# Compatible factors never repeat a square, so these variables are independent.
@cache
def literals(f):
    return {e: (1 << (c+1)) | desc for c in f for e, desc in arcs[c]}

def equation(f, h):
    m = support[f] & support[h]
    assert m.bit_count() == 2
    i, j = (m & -m).bit_length()-1, m.bit_length()-1
    a, b = literals(f), literals(h)
    return 1 ^ a[i] ^ a[j] ^ b[i] ^ b[j]

def insert(B, equations):
    for w in equations:
        while w > 1:
            j = w.bit_length()-1
            if j not in B:
                B[j] = w
                break
            w ^= B[j]
        if w == 1:
            return False
    return True

n = len(orbits)
single = [[equation(f, h) for f, h in combinations(o, 2)] for o in orbits]
ok = [insert({}, eq) for eq in single]
adj = [0]*n
for i, j in combinations(range(n), 2):
    if all((support[orbits[i][0]] & support[h]).bit_count() == 2 for h in orbits[j]):
        adj[i] |= 1 << j
        adj[j] |= 1 << i

@cache
def cross(i, j):
    return tuple(equation(f, h) for f in orbits[i] for h in orbits[j])

def maximum(signed):
    best, basis = (), {}
    def visit(chosen, remaining, B):
        nonlocal best, basis
        if len(chosen) > len(best):
            best, basis = chosen, B
        while remaining and len(chosen) + remaining.bit_count() > len(best):
            bit = remaining & -remaining
            remaining ^= bit
            i = bit.bit_length()-1
            C = B
            if signed:
                C = B.copy()
                if not insert(C, single[i]) or not all(insert(C, cross(j, i)) for j in chosen):
                    continue
            visit(chosen + (i,), remaining & adj[i], C)
    pool = sum(1 << i for i in range(n) if not signed or ok[i])
    visit((), pool, {})
    return best, basis

unsigned, _ = maximum(False)
best, B = maximum(True)
print("unsigned compatible orbit pairs, signable single orbits, exact unsigned/signed maxima:",
      sum(x.bit_count() for x in adj)//2, sum(ok), len(unsigned), len(best))

sol = 0
for j, w in sorted(B.items()):
    if (w & 1) ^ ((w & sol).bit_count() & 1):
        sol |= 1 << j

rows = [f for i in best for f in orbits[i]]
assert len({c for f in rows for c in f}) == 4*len(rows)
W = np.zeros((16+len(rows), 121), dtype=np.int16)
W[:16, 120] = 1
for e, (u, v) in enumerate(edges):
    W[u, e], W[v, e] = 1, -1
for r, f in enumerate(rows, 16):
    for c in f:
        for e, desc in arcs[c]:
            W[r, e] = (-1)**(desc ^ ((sol >> (c+1)) & 1))

I = np.eye(len(W), dtype=np.int16)
A = abs(W)
assert np.array_equal(A @ A.T, 14*I + 2)
assert np.array_equal(W @ W.T, 16*I)
print("verified partial signed support shape:", W.shape)
for i in best:
    print("seed cycles:", [cycles[c] for c in orbits[i][0]],
          "reversal masks in the seven translates:",
          [sum(((sol >> (c+1)) & 1) << j for j, c in enumerate(f)) for f in orbits[i]])

if len(best) == 15:
    N = np.zeros((242, 242), dtype=np.int16)
    N[::2, ::2] = N[1::2, 1::2] = (W == 1)
    N[::2, 1::2] = N[1::2, ::2] = (W == -1)
    I = np.eye(242, dtype=np.int16)
    assert np.all(N.sum(0) == 16) and np.all(N.sum(1) == 16)
    assert np.array_equal(N @ N.T, 15*I + 1 - I[np.arange(242)^1])
    print("full lifted certificate verified")
```
