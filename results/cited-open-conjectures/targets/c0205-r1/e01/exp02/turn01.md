```python
from collections import Counter
from itertools import combinations
import random
import time

rng = random.Random(261014979)
blocks = [list(range(5)), list(range(5, 11)), list(range(11, 18))]
n = 18
bits = [1 << i for i in range(n)]
internal = [(u, v) for B in blocks for u in B for v in B if u != v]
blockid = {v: j for j, B in enumerate(blocks) for v in B}

def vertices(mask):
    while mask:
        b = mask & -mask
        yield b.bit_length() - 1
        mask ^= b

def transpose(g):
    h = [0] * len(g)
    for u, row in enumerate(g):
        for v in vertices(row):
            h[v] |= 1 << u
    return h

def flood(g, start, gone):
    seen = front = 1 << start
    while front:
        nxt = 0
        for v in vertices(front):
            nxt |= g[v]
        front = nxt & ~(seen | gone)
        seen |= front
    return seen

def path_interior(g, h, u, v, gone):
    # Return the interior of one shortest bypass, or -1 if none exists.
    dest = 1 << v
    if g[u] & dest:
        return 0
    common = g[u] & h[v] & ~gone
    if common:
        return common & -common
    seen = 1 << u
    front = g[u] & ~gone
    layers = []
    while front:
        layers.append(front)
        end = front & h[v]
        if end:
            last = end & -end
            interior = last
            for layer in reversed(layers[:-1]):
                opts = layer & h[last.bit_length() - 1]
                last = opts & -opts
                interior |= last
            return interior
        seen |= front
        nxt = 0
        for x in vertices(front):
            nxt |= g[x]
        front = nxt & ~(seen | gone)
    return -1

def survives_without_arc(g, h, u, v):
    # The arc has already been removed. Any separator must hit the first
    # bypass, then, after its first hit, must also hit the second bypass.
    if (g[u] & h[v]).bit_count() >= 3:
        return True
    p = path_interior(g, h, u, v, 0)
    if p == -1:
        return False
    for a in vertices(p):
        ban = 1 << a
        q = path_interior(g, h, u, v, ban)
        if q == -1:
            return False
        for b in vertices(q):
            if path_interior(g, h, u, v, ban | (1 << b)) == -1:
                return False
    return True

def audit(g):
    # Independent exhaustive check directly from the definitions.
    m = len(g)
    full = (1 << m) - 1
    subsets = [sum(1 << x for x in s) for j in range(3)
               for s in combinations(range(m), j)]
    h = transpose(g)
    for s in subsets:
        live = full ^ s
        root = (live & -live).bit_length() - 1
        assert flood(g, root, s) == live == flood(h, root, s)
    critical, redundant = {}, []
    for u, row in enumerate(g):
        for v in vertices(row):
            g[u] ^= 1 << v
            for s in subsets:
                if not s & ((1 << u) | (1 << v)) and not flood(g, u, s) & (1 << v):
                    critical[u, v] = tuple(vertices(s))
                    break
            else:
                redundant.append((u, v))
            g[u] ^= 1 << v
    return len(subsets), critical, redundant

control = [sum(1 << j for j in range(i // 3 * 3, i // 3 * 3 + 3) if j != i)
           | (1 << ((i + 3) % 9)) for i in range(9)]
ksets, crit, red = audit(control)
assert len(crit) == 27 and not red
print("K3-block control: deletion sets, critical arcs, redundant arcs =", ksets, len(crit), len(red))

def trial(mode):
    g = [0] * n
    for u, v in internal:
        g[u] |= bits[v]
    incoming, tails, overlaps = [], [], []
    for B in blocks:
        T = B[:3]
        r = rng.randrange(max(0, 6 - len(B)), 4)
        I = rng.sample(T, r) + rng.sample(B[3:], 3 - r)
        rng.shuffle(I)
        incoming.append(I)
        tails.append(T)
        overlaps.append(r)
    for j in range(3):
        for u, v in zip(tails[j], incoming[(j + 1) % 3]):
            g[u] |= bits[v]
    h = transpose(g)
    order = internal.copy()
    rng.shuffle(order)
    if mode:
        highout = set()
        for B in blocks:
            highout.update(rng.sample(B, rng.randint(1, len(B) - 1)))
        order.sort(key=lambda e: rng.random() + (0.8 if mode == 1 else 2.0)
                   * (e[0] in highout and e[1] not in highout), reverse=True)
    for u, v in order:
        du, dv = g[u].bit_count(), h[v].bit_count()
        if du <= 3 or dv <= 3:
            continue
        if (du == 4 and h[u].bit_count() == 3) or (dv == 4 and g[v].bit_count() == 3):
            continue
        g[u] ^= bits[v]
        h[v] ^= bits[u]
        if not survives_without_arc(g, h, u, v):
            g[u] |= bits[v]
            h[v] |= bits[u]
    redundant = []
    byblock = [0, 0, 0]
    for u, v in internal:
        if not (g[u] & bits[v]) or g[u].bit_count() == 3 or h[v].bit_count() == 3:
            continue
        g[u] ^= bits[v]
        h[v] ^= bits[u]
        if survives_without_arc(g, h, u, v):
            redundant.append((u, v))
            byblock[blockid[u]] += 1
        g[u] |= bits[v]
        h[v] |= bits[u]
    assert all(min(g[u].bit_count(), h[u].bit_count()) >= 3 and
               max(g[u].bit_count(), h[u].bit_count()) >= 4 for u in range(n))
    return g, overlaps, redundant, byblock

hist = [Counter() for _ in range(3)]
local = {}
best = None
started = time.monotonic()
for t in range(18000):
    mode = t % 3
    g, ov, red, by = trial(mode)
    hist[mode][len(red)] += 1
    for j, r in enumerate(ov):
        local.setdefault((len(blocks[j]), r), Counter())[by[j]] += 1
    key = (len(red), sum(row.bit_count() for row in g))
    if best is None or key < best[0]:
        best = (key, g[:], ov, red, by, t, mode)
    if not red or time.monotonic() - started > 125:
        break

key, g, ov, red, by, tbest, mode = best
ksets, crit, direct_red = audit(g)
assert set(red) == set(direct_red)
h = transpose(g)
print("completed restarts =", sum(map(lambda c: sum(c.values()), hist)))
for i, c in enumerate(hist):
    print("mode", i, "score histogram", sorted(c.items()))
print("local (size,port overlap): (minimum redundant, frequency at minimum, trials)")
print({k: (min(c), c[min(c)], sum(c.values())) for k, c in sorted(local.items())})
print("best: (score,arcs), zero-based trial, mode, overlaps, scores by block =", key, tbest, mode, ov, by)
print("best adjacency rows (integer out-neighbor masks; bit 0 = vertex 0):", g)
print("degree pairs (out,in):", [(a.bit_count(), b.bit_count()) for a, b in zip(g, h)])
print("direct audit: strong deletion sets, critical arcs, redundant arcs =", ksets, len(crit), direct_red)
if not direct_red:
    print("per-arc separator certificate (u,v): deleted vertices =", crit)
```
