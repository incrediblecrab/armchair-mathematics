```python
import itertools, math, time
from collections import Counter
from fractions import Fraction
import numpy as np
import sympy as sp

start = time.monotonic()
edges = [(i, j) for i in range(5) for j in range(5) if i != j]
cyclic = sum(1 << k for k, (i, j) in enumerate(edges) if j == (i+1) % 5)
n, r = 21, 11
N = 1 << n
masks = np.arange(N, dtype=np.int32)
card = np.zeros(N, dtype=np.int8)
for k in range(n):
    b = 1 << k
    card[b:2*b] = 1 + card[:b]

# Over F_3 a balanced, unpinned component has three choices of potential;
# every other component is forced to zero. This also handles isolates.
yy = np.arange(3**10, dtype=np.int32)
y = [(yy // 3**i) % 3 for i in range(10)]
pos = (y[0] != 0).astype(np.int32) << 20
neg = pos.copy()
for k, (i, j) in enumerate(edges):
    pos |= (y[i] != y[5+j]).astype(np.int32) << k
    neg |= ((y[i] + y[5+j]) % 3 != 0).astype(np.int32) << k
log3 = np.full(3**10+1, -1, dtype=np.int8)
log3[[3**i for i in range(11)]] = np.arange(11)

def polynomial(signing):
    violations = pos ^ ((pos ^ neg) & signing)
    cnt = np.bincount(violations, minlength=N).astype(np.int32)
    for k in range(n):
        b = 1 << k
        a = cnt.reshape(-1, 2*b)
        a[:, b:] += a[:, :b]
    nullity = log3[cnt]
    assert nullity.min() >= 0
    rank = card - nullity
    assert rank[0] == 0 and rank[-1] == r
    cl = masks.copy()
    for k in range(n):
        b = 1 << k
        a = rank.reshape(-1, 2*b)
        c = cl.reshape(-1, 2*b)
        c[:, :b] |= (a[:, :b] == a[:, b:]).astype(np.int32) * b
    flats = np.flatnonzero(cl == masks).astype(np.int32)
    levels = [flats[rank[flats] == i] for i in range(r+1)]
    bottom = int(cl[0])
    assert levels[0].tolist() == [bottom] and levels[r].tolist() == [N-1]
    local = np.empty(N, dtype=np.int32)
    for level in levels:
        local[level] = np.arange(len(level), dtype=np.int32)

    # B_G = (-1)^rk(G) F*_{bottom,G}. By Props. 4.6-4.7, if
    # S_G = sum_{F<G} B_F and d=rk(G), then
    # (1-x)B_G = x^(d+1) S_G(1/x) - S_G(x),
    # x H*_{bottom,G} = (-1)^d (B_G + S_G).
    # Compute each strict subflat sum via the unique increasing cover-label
    # chain in each interval (§6.1), not via all saturated chains.
    assert 8 * 2**(r+1) * math.perm(n, r) < 2**63
    B = np.ones((1, 1), dtype=np.int64)
    incoming = [None] * n
    for k in range(r):
        level = levels[k]
        d = k + 1
        S = np.zeros((len(levels[d]), d), dtype=np.int64)
        acc = B
        for j in range(n):
            prev = incoming[j]
            if prev is not None:
                dest, val = prev
                np.add.at(acc[:, :k], dest, val)
            b = 1 << j
            upper = cl[level | b]
            # Each cover is visited only at the least element it adds.
            use = ((upper ^ level) & (2*b-1)) == b
            dest = local[upper[use]]
            val = acc[use]
            np.add.at(S, dest, val)
            incoming[j] = (dest, val) if d < r else None
        pad = np.zeros((len(levels[d]), d+2), dtype=np.int64)
        pad[:, :d] = S
        B = np.cumsum(pad[:, ::-1] - pad, axis=1)[:, :d+1]
        assert np.array_equal(B, B[:, ::-1])
    h = [(-1)**r * int(v) for v in B[0, 1:] + pad[0, 1:r+1]]
    assert h == h[::-1] and min(h) > 0
    # Independent constant-term check: spanning-subset expansion of Möbius
    # after deleting the dual loops (otherwise this expansion cancels).
    spanning = (rank == r) & ((masks & bottom) == 0)
    mu = int(np.sum(1 - 2*(card[spanning] & 1), dtype=np.int64))
    assert h[0] == (-1)**r * mu
    g = []
    for k in range((r-1)//2+1):
        g.append(h[k] - sum(v * math.comb(r-1-2*j, k-j)
                             for j, v in enumerate(g)))
    return h, g, bottom, list(map(len, levels))

# Lexicographic spanning tree; switch vertices to make its nine edges positive.
parent = list(range(10))
def root(i):
    while parent[i] != i:
        i = parent[i]
    return i
adj = [[] for _ in range(10)]
stars = [0]*10
chords = []
for k, (i, j) in enumerate(edges):
    j += 5
    stars[i] |= 1 << k
    stars[j] |= 1 << k
    a, b = root(i), root(j)
    if a == b:
        chords.append(k)
    else:
        parent[a] = b
        adj[i].append((j, k))
        adj[j].append((i, k))
assert len(chords) == 11

def normal(m):
    out = m
    stack = [(0, -1, 0)]
    while stack:
        i, prev, flip = stack.pop()
        if flip:
            out ^= stars[i]
        stack.extend((j, i, flip ^ ((m >> k) & 1))
                     for j, k in adj[i] if j != prev)
    return out

perms = []
for p in itertools.permutations(range(1, 5)):
    p = (0,) + p
    perms.append([edges.index((p[i], p[j])) for i, j in edges])
def orbit(m):
    return {normal(sum(1 << pm[k] for k in chords if m & (1 << k)))
            for pm in perms}

todo = {sum(1 << k for j, k in enumerate(chords) if s & (1 << j))
        for s in range(1 << 11)}
orbits = {}
while todo:
    m = min(todo)
    o = orbit(m)
    assert min(o) == m and o <= todo
    orbits[m] = len(o)
    todo -= o
cycrep = min(orbit(normal(cyclic)))
print("chord bit indices:", chords, "orbit size histogram:", sorted(Counter(orbits.values()).items()),
      "cyclic raw/normalized/representative:", cyclic, normal(cyclic), cycrep, flush=True)

x = sp.Symbol("x")
def rootinfo(a):
    p = sp.Poly.from_list(a[::-1], gens=x, domain=sp.ZZ)
    q = p.sqf_part()
    return p.degree(), q.degree(), int(q.count_roots(-sp.oo, 0))

checked = {}
remaining = [m for m in sorted(orbits) if m not in (0, cycrep)]
for name, raw, rep in ([("cyclic", cyclic, cycrep), ("positive", 0, 0)]
                       + [("orbit", m, m) for m in remaining]):
    if name == "orbit" and time.monotonic() - start > 240:
        print("first untested representative:", rep, flush=True)
        break
    t0 = time.monotonic()
    h, g, bottom, profile = polynomial(raw)
    dg, ds, nr = rootinfo(g)
    if name != "orbit" or nr != ds:
        print(name, "negative-edge mask:", raw, "bottom mask:", bottom,
              "flat counts:", profile, "H* ascending:", h, "G ascending:", g,
              "G (degree,squarefree degree,negative roots):", (dg, ds, nr),
              "H* same test:", rootinfo(h),
              "seconds:", round(time.monotonic()-t0, 2), flush=True)
    if nr != ds:
        print("deficient gamma root count; inspect the full H* test above", flush=True)
        break
    checked[rep] = g
    if len(checked) % 20 == 0:
        print("certified representatives:", len(checked), flush=True)

print("certified orbits:", len(checked), "/", len(orbits),
      "normalized signings covered:", sum(orbits[m] for m in checked), "/ 2048")
if checked and all(len(g) == 6 and g[-1] > 0 for g in checked.values()):
    probes = sorted({Fraction(-a, b) for a in range(1, 13) for b in range(1, 81)}
                    | {Fraction(-1, 2**k) for k in range(7, 17)})
    def ev(g, z):
        a, b = z.numerator, z.denominator
        return sum(c*a**j*b**(5-j) for j, c in enumerate(g))
    points, last = [], None
    for sgn in (1, -1, 1, -1):
        viable = [z for z in probes if (last is None or z > last)
                  and all(sgn*ev(g, z) > 0 for g in checked.values())]
        if not viable:
            break
        # Prefer a simple fraction in the first viable sign interval.
        a = viable[0]
        run = list(itertools.takewhile(lambda z: z in set(viable),
                                       itertools.dropwhile(lambda z: z < a, probes)))
        last = min(run, key=lambda z: (abs(z.numerator)+z.denominator, z))
        points.append(last)
    print("common interior separators:", [str(z) for z in points],
          "minimum signed denominator-cleared values:",
          [min((-1)**i * ev(g, z) for g in checked.values()) for i, z in enumerate(points)])
```
