```python
from itertools import combinations, permutations, product
from collections import Counter
import numpy as np

V = range(6)
pairs = list(combinations(V, 2))
pc = int.bit_count

def relabel(rows, order):
    return tuple(sum(1 << j for j, v in enumerate(order) if rows[u] >> v & 1)
                 for u in order)

def transpose(rows):
    return tuple(sum(1 << i for i, r in enumerate(rows) if r >> j & 1)
                 for j in range(len(rows)))

blocks = set()
retained = fixed = redirects = 0
for bits in range(1 << 15):
    rows = [0] * 6
    for i, (u, v) in enumerate(pairs):
        if bits >> i & 1:
            u, v = v, u
        rows[u] |= 1 << v
    scores = tuple(map(pc, rows))
    if sorted(scores) != [2, 2, 2, 3, 3, 3]:
        continue
    retained += 1
    # Every marking is relabelable to this one before redirection.
    if scores != (2, 2, 2, 3, 3, 3):
        continue
    fixed += 1
    for t, b, c in product(V, range(3, 6), range(3)):
        if t == c or not (rows[t] >> b & 1) or rows[t] >> c & 1:
            continue
        redirects += 1
        z = rows.copy()
        z[t] ^= (1 << b) | (1 << c)
        # Heavy degrees distinguish c and b; the two remaining pairs may swap.
        blocks.add(min(relabel(z, (c,) + m + u + (b,))
                       for m in permutations(i for i in range(3) if i != c)
                       for u in permutations(i for i in range(3, 6) if i != b)))
blocks = sorted(blocks)
assert retained == 20 * fixed
degree = (0, 1, 1, 2, 2, 3)
assert all(tuple(4 - pc(r) for r in transpose(z)) == degree for z in blocks)
print("tournaments retained / fixed marking / labeled redirects at fixed marking / block classes:",
      retained, fixed, redirects, len(blocks), flush=True)

choices = [[sum(1 << j for j in s) for s in combinations(range(1, 6), d)]
           for d in degree]
trees = []
for rows in product(*choices):
    if tuple(map(pc, transpose(rows))) != degree:
        continue
    left = 2
    while True:
        right = 0
        for i in range(1, 6):
            if left >> i & 1:
                right |= rows[i]
        nxt = sum(1 << i for i in range(1, 6) if rows[i] & right)
        if nxt == left:
            break
        left = nxt
    if left == 62:
        trees.append(rows)
assert len(trees) == len(set(trees)) == 144

# For a putative cut A,S,B, I = A intersect Y, J = B intersect X.
# code[I,J,t] flags a zero H-crossing by bit 9, or the unique crossing
# by its edge bit 0..8 in tree t. Two or more crossings contribute nothing.
rect = [sum(j << (6*y) for y in V if i >> y & 1)
        for i in range(64) for j in range(64)]
code = np.zeros((4096, 144), dtype=np.uint16)
for t, rows in enumerate(trees):
    edges = [1 << (6*y+x) for y in V for x in V if rows[y] >> x & 1]
    h = sum(edges)
    lookup = {e: 1 << a for a, e in enumerate(edges)}
    lookup[0] = 512
    code[:, t] = [lookup.get(h & r, 0) for r in rect]

# For P and for the unreversed generator of Q, free[z] lists vertices
# outside z with no arc into z. These are allowed A_X and B_Y respectively.
pop = np.array([pc(v) for v in range(64)], dtype=np.int16)
free = np.array([[sum(1 << v for v in V if not ((1 << v | rows[v]) & z))
                  for z in range(64)] for rows in blocks], dtype=np.uint8)
size = pop[None, :] + pop[free]
I, J = np.divmod(np.arange(4096), 64)
keep = code.any(axis=1) & (size.max(axis=0)[I] + size.max(axis=0)[J] >= 10)
I, J, code = I[keep], J[keep], code[keep]
fs = list(permutations(range(3)))
fmap = np.array([[sum(1 << f[v] for v in range(3) if z >> v & 1)
                  for z in range(8)] for f in fs], dtype=np.uint8)
decode = np.array([pc(v) if v < 512 else 10 for v in range(1024)])
hist = np.zeros(11, dtype=np.int64)
best = -1
winner = None
samples = []
for a, p in enumerate(blocks):
    u_all = free[a, J]
    p_ok = (I != 0) | (u_all != 0)
    for b, qbase in enumerate(blocks):
        w_all = free[b, I]
        total = size[a, J] + size[b, I]
        ix = np.flatnonzero(p_ok & ((J != 0) | (w_all != 0)) & (total >= 10))
        u, w, slack = u_all[ix] & 7, w_all[ix] & 7, total[ix] - 10
        # F is a matching: each conflicting F-edge costs exactly one vertex.
        # If I=0 one may keep all U, and if J=0 one may keep all W.
        # I=J=0 never qualifies (maximum total 9).
        fits = pop[fmap[:, u] & w[None, :]] <= slack[None, :]
        for fidx, use in enumerate(fits):
            flags = np.bitwise_or.reduce(code[ix[use]], axis=0, initial=np.uint16(0))
            scores = decode[flags]
            counts = np.bincount(scores, minlength=11)
            hist += counts
            seen = np.flatnonzero(counts[:10])
            if len(seen) and seen[-1] > best:
                best = int(seen[-1])
                t = int(np.flatnonzero(scores == best)[0])
                winner = (a, b, fidx, t, int(flags[t]))
            if fidx == (a + b) % 6 and (a * len(blocks) + b) % 137 == 0:
                t = (53*a + 37*b + fidx) % 144
                samples.append((a, b, fidx, t, int(flags[t])))

assert hist.sum() == len(blocks)**2 * 6 * 144
print("ordered completions:", int(hist.sum()), "not strongly 3-connected:", int(hist[10]))
print("strong histogram (# simultaneous critical heavy arcs 0..9):", hist[:10].tolist())
print("maximum:", best, flush=True)

def expand(a, b, fidx, t):
    p, q = blocks[a], transpose(blocks[b])
    f, h = fs[fidx], trees[t]
    adj = [p[x] | (1 << (6 + f[x]) if x < 3 else 0) for x in V]
    adj += [(q[y] << 6) | h[y] for y in V]
    heavy = [(6+y, x) for y in V for x in V if h[y] >> x & 1]
    return adj, heavy

def reach(adj, u, deleted):
    reached = frontier = 1 << u
    while frontier:
        step = 0
        while frontier:
            bit = frontier & -frontier
            frontier ^= bit
            step |= adj[bit.bit_length()-1]
        frontier = step & ~deleted & ~reached
        reached |= frontier
    return reached

deletions = [(s, sum(1 << v for v in s)) for d in range(3)
             for s in combinations(range(12), d)]

def verify(case, full=False):
    a, b, fidx, t, flags = case
    adj, heavy = expand(a, b, fidx, t)
    strong = all(reach(adj, u, mask) == (4095 ^ mask)
                 for _, mask in deletions for u in range(12) if not (mask >> u & 1))
    assert strong == (not bool(flags & 512)), case
    if not strong:
        return
    arcs = [(u, v) for u, row in enumerate(adj) for v in range(12) if row >> v & 1]
    cert = {}
    for u, v in arcs if full else heavy:
        alt = adj.copy()
        alt[u] ^= 1 << v
        for s, mask in deletions:
            if not (mask & ((1 << u) | (1 << v))) and not (reach(alt, u, mask) >> v & 1):
                cert[u, v] = s
                break
    assert sum(1 << j for j, e in enumerate(heavy) if e in cert) == flags, case
    if full:
        assert all(e in cert for e in arcs if e not in heavy)
        print("maximizer indices (P, generator of Q, F, tree):", case[:4])
        print("out-neighbors on vertices 0..11:", [[v for v in range(12) if r >> v & 1] for r in adj])
        print("degree pairs (in,out):", list(zip(map(pc, transpose(adj)), map(pc, adj))))
        print("direct all-source connectivity checks passed for all", len(deletions), "deletion sets")
        print("critical heavy arcs with separator:", [(e, cert[e]) for e in heavy if e in cert])
        print("removable heavy arcs:", [e for e in heavy if e not in cert])
        if flags == 511:
            print("full counterexample certificate:", sorted(cert.items()))

for sample in samples:
    verify(sample)
if winner is not None:
    verify(winner, full=True)
print("independent direct-reachability spot checks:", len(samples), flush=True)
```
