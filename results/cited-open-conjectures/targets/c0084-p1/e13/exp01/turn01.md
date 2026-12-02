```python
import numpy as np
from collections import Counter

# Diagram 1-2-3-4-5, with 6 attached to 3.
adj = [(1,), (0, 2), (1, 3, 5), (2, 4), (3,), (2,)]
def pairing(i, b):
    return 2*b[i] - sum(b[j] for j in adj[i])

def simple(i, b):
    c = list(b)
    c[i] -= pairing(i, b)
    return tuple(c)

roots = [tuple(int(i == j) for j in range(6)) for i in range(6)]
seen = set(roots)
for b in roots:
    for i in range(6):
        c = simple(i, b)
        if c not in seen:
            seen.add(c)
            roots.append(c)
ri = {b: i for i, b in enumerate(roots)}
positive = [b for b in roots if min(b) >= 0]
assert len(roots) == 72 and len(positive) == 36
identity = bytes(range(72))

def reflection_table(b):
    B = [pairing(i, b) for i in range(6)]
    perm = []
    for c in roots:
        k = sum(u*v for u, v in zip(B, c))
        perm.append(ri[tuple(v-k*u for v, u in zip(c, b))])
    return bytes.maketrans(identity, bytes(perm))

T = [reflection_table(b) for b in positive]
S = T[:6]
assert positive[:6] == roots[:6]

# BFS by prepending a simple reflection gives lengths and reduced words.
elements, index = [identity], {identity: 0}
length, parent, first, left = [0], [0], [0], []
for x, g in enumerate(elements):
    row = []
    for i, s in enumerate(S):
        h = g.translate(s)
        y = index.get(h)
        if y is None:
            y = len(elements)
            elements.append(h)
            index[h] = y
            length.append(length[x]+1)
            parent.append(x)
            first.append(i)
        row.append(y)
    left.append(row)
N = len(elements)
assert N == 51840 and max(length) == 36
L = np.asarray(left, dtype=np.uint16)
del left
ell = np.asarray(length, dtype=np.int16)
pa, fi = np.asarray(parent), np.asarray(first)
R = np.empty_like(L)
R[0] = L[0]
sigma = np.zeros(N, dtype=np.uint16)
flip = np.array([4, 3, 2, 1, 0, 5])
for k in range(1, 37):
    ids = np.flatnonzero(ell == k)
    R[ids] = L[R[pa[ids]], fi[ids, None]]
    sigma[ids] = L[sigma[pa[ids]], flip[fi[ids]]]
assert np.array_equal(sigma[sigma], np.arange(N))
assert np.count_nonzero(sigma == np.arange(N)) == 1152
desc = ((ell[R] < ell[:, None]) @ (1 << np.arange(6))).tolist()

NB = np.empty((N, 36), dtype=np.uint16)
for j, t in enumerate(T):
    NB[:, j] = [index[g.translate(t)] for g in elements]
assert np.array_equal((ell[NB] < ell[:, None]).sum(axis=1), ell)
nb = NB.tolist()
covers = [tuple(y for y in row if length[y]+1 == length[x])
          for x, row in enumerate(nb)]
del elements, index

def downward(bits):
    # Propagate through FULL Bruhat covers, even at nonmaximal vertices.
    for x in range(N-1, 0, -1):
        v = bits[x]
        if v:
            for y in covers[x]:
                bits[y] |= v

def count_planes(pool):
    # Bit j of each input is one membership indicator for top j.
    planes = []
    while len(pool) > 1:
        carry = []
        while len(pool) > 2:
            a, b, c = pool.pop(), pool.pop(), pool.pop()
            u = a ^ b
            pool.append(u ^ c)
            carry.append((a & b) | (u & c))
        if len(pool) == 2:
            a, b = pool
            planes.append(a ^ b)
            carry.append(a & b)
        else:
            planes.append(pool[0])
        pool = carry
    return planes + pool

stats = [Counter(), Counter()]  # fixed tops; nonfixed orbit representatives
examples = {}
for K in range(64):
    tops = [w for w in range(N) if desc[w] == K and w <= sigma[w]]
    if not tops:
        continue
    U = (1 << len(tops))-1
    F = sum(1 << j for j, w in enumerate(tops) if w == sigma[w])
    H = U ^ F

    def tally(key, bits):
        stats[0][key] += (bits & F).bit_count()
        stats[1][key] += (bits & H).bit_count()

    def remember(tag, bits, x):
        if not bits:
            return
        w = tops[(bits & -bits).bit_length()-1]
        item = (length[w], length[x], w, x, K)
        if tag not in examples or item < examples[tag]:
            examples[tag] = item

    tally("tops", U)
    inside = [0]*N
    for j, w in enumerate(tops):
        inside[w] = 1 << j
    downward(inside)
    lp = [sum(1 << j for j, w in enumerate(tops) if (length[w] >> k) & 1)
          for k in range(6)]
    maxima = [x for x in range(N) if desc[x] & K == K and inside[x]]
    pos = [0]*N
    for x in maxima:
        member = inside[x]
        d = count_planes([inside[y] for y in nb[x]])
        assert len(d) == 6
        gt, eq = 0, U
        for a, b in zip(d, lp):  # least significant plane first
            same = ~(a ^ b)
            gt = (a & ~b) | (gt & same)
            eq &= same
        p, z = member & gt, member & eq
        assert (p | z) == member and not (p & z)
        pos[x] = p
        tally("comparable", member)
        tally("zero", z)

    shadow = pos.copy()
    downward(shadow)
    active = badtops = 0
    for x in maxima:
        need = shadow[x] & ~pos[x]
        if not need:
            continue
        assert not (need & ~inside[x])
        tally("need", need)
        active |= need
        by_jump = {}
        for y in nb[x]:
            jump = length[y]-length[x]
            if jump > 0 and pos[y] & need:
                by_jump[jump] = by_jump.get(jump, 0) | (pos[y] & need)
        rem = need
        for jump, hits in sorted(by_jump.items()):
            fresh = rem & hits
            if fresh:
                tally("shortest_jump_"+str(jump), fresh)
                remember("nonfixed_jump_"+str(jump), fresh & H, x)
            rem &= ~hits
        tally("residual", rem)
        badtops |= rem
        remember("counterexample", rem, x)
    tally("tops_needing_witness", active)
    tally("tops_with_residual", badtops)

assert stats[0]["tops"] == 1152 and stats[1]["tops"] == 25344
for name, counts in zip(("fixed", "nonfixed_orbit_reps"), stats):
    print(name, dict(sorted(counts.items())))
print("all_tops_weighted",
      {k: stats[0][k]+2*stats[1][k] for k in sorted(stats[0] | stats[1])})

def word(v):
    out = []
    while v:
        out.append(first[v])
        v = parent[v]
    return out

def show(v):
    return "".join(str(i+1) for i in word(v)) or "e"

def ideal(v):
    a = np.zeros(N, dtype=bool)
    a[0] = True
    for s in word(v):
        a |= a[R[:, s]]
    return a

def below(x, z):
    for s in word(z):
        y = int(L[x, s])
        if length[y] < length[x]:
            x = y
    return x == 0

# Independent recount: build the ideal by subwords, then count RIGHT
# reflections by multiplying out their words. Report actual left edge labels.
for tag, (_, _, w, x, K) in sorted(examples.items()):
    I = ideal(w)
    vertices = np.flatnonzero(I)
    degree = np.zeros(N, dtype=np.int16)
    for t in nb[0]:
        ys = vertices
        for s in word(t):
            ys = R[ys, s]
        degree[vertices] += I[ys]
    assert np.array_equal(degree[vertices], I[NB[vertices]].sum(axis=1))
    ends = sorted((length[y]-length[x], show(y), int(degree[y]), show(nb[0][j]))
                  for j, y in enumerate(nb[x])
                  if I[y] and length[y] > length[x] and desc[y] & K == K)
    z = next(int(v) for v in vertices if degree[v] > length[w]
             and desc[v] & K == K and below(x, v))
    assert ideal(z)[x] and I[x] and degree[x] == length[w]
    jumps = [a for a, _, d, _ in ends if d > length[w]]
    if tag == "counterexample":
        assert not jumps
    else:
        assert min(jumps) == int(tag.rsplit("_", 1)[1])
    print(tag, "w", show(w), "K", [i+1 for i in range(6) if K >> i & 1],
          "length", length[w], "ideal_size", len(vertices),
          "x,degree", (show(x), int(degree[x])),
          "z,degree", (show(z), int(degree[z])),
          "eligible_(jump,endpoint,degree,left_label)", ends)
```
