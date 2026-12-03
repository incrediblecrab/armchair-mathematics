```python
from itertools import combinations_with_replacement, product
from functools import reduce
from operator import or_
from hashlib import sha256
import numpy as np

V = range(24)
ALL = (1 << 24) - 1
free = [base + d for base in (0x300c, 0x320c, 0x330c) for d in range(4)]
survivors = (0x300c, 0x300d)

def graph(mask):
    profiles = [{i, (i+2) % 6} for i in range(6)] + [{j, j+3} for j in range(3)]
    adj = [0] * 24
    for v in V:
        for u in range(v):
            if v < 6:
                edge = v-u in (1, 5)
            elif u < 6:
                edge = u in profiles[(v-6)//2]
            else:
                i, j, p = (u-6)//2, (v-6)//2, (u^v) & 1
                if i == j:
                    t = int(i >= 6)
                elif j < 6:
                    t = 2*min(j-i, 6-j+i) + p
                elif i >= 6:
                    t = 8 + p
                else:
                    t = 10 + 2*((j-6-i) % 3) + p
                edge = (mask >> t) & 1
            if edge:
                adj[u] |= 1 << v
                adj[v] |= 1 << u
    return adj

def path_counts(adj):
    counts = [0] * 7
    def visit(v, available, order):
        counts[order] += 1
        if order == 6:
            return
        choices = adj[v] & available
        later = available & ~adj[v]
        while choices:
            bit = choices & -choices
            choices ^= bit
            visit(bit.bit_length()-1, later, order+1)
    for s in V:
        visit(s, ALL ^ (1 << s), 1)
    return counts[1:]

spaces = {}
for k in (1, 2, 3):
    cs = list(combinations_with_replacement(V, k))
    index = {c: i for i, c in enumerate(cs)}
    lift = np.fromiter((index[tuple(sorted(c))] for c in product(V, repeat=k)),
                       dtype=np.int32).reshape((24,) * k)
    canonical = tuple(np.array(column) for column in zip(*cs))
    spaces[k] = cs, index, lift, canonical

def solve(k, closed, moves):
    cs, index, lift, canonical = spaces[k]
    safe = np.array([ALL ^ reduce(or_, (closed[u] for u in c)) for c in cs],
                    dtype=np.uint32)
    history = [safe]
    while True:
        w = history[-1]
        # back[C'] has r iff some allowed robber reply lies in W[C'].
        back = np.zeros_like(w)
        for r in V:
            back[(w & closed[r]) != 0] |= 1 << r
        a = back[lift]
        # Intersect over the Cartesian product of the cops' closed neighborhoods.
        for axis in range(k):
            b = np.moveaxis(a, axis, 0)
            b = np.stack([np.bitwise_and.reduce(b[nbr], axis=0) for nbr in moves])
            a = np.moveaxis(b, 0, axis)
        nxt = safe & a[canonical]
        assert not np.any(nxt & ~w)
        if np.array_equal(nxt, w):
            return history
        history.append(nxt)

def detail(k, closed, moves, hist):
    cs, index, _, _ = spaces[k]
    w = hist[-1]
    print("  k =", k, "safe-state counts:", [sum(int(x).bit_count() for x in h) for h in hist])
    print("  final placements with a robber start:", np.count_nonzero(w), "/", len(cs))
    if np.all(w != 0):
        print("  W sha256 (lexicographic cop multisets, uint32 little-endian):",
              sha256(w.astype("<u4").tobytes()).hexdigest())
        return
    depth = next(j for j, h in enumerate(hist) if np.any(h == 0))
    i = min((i for i in range(len(cs)) if hist[depth][i] == 0),
            key=lambda i: (int(hist[0][i]).bit_count(), cs[i]))
    c = cs[i]
    print("  fastest cop start:", c, "capture within", depth+1, "cop turns")
    if depth:
        dests = sorted({tuple(sorted(x)) for x in product(*(moves[v] for v in c))})
        for r in V:
            if int(hist[0][i]) & (1 << r):
                d = next(d for d in dests if not (closed[r] & int(hist[depth-1][index[d]])))
                undominated = ALL ^ reduce(or_, (closed[v] for v in d))
                print("   robber", r, "-> cop multiset", d, "undominated legal replies:",
                      [v for v in moves[r] if undominated & (1 << v)])

for m in free:
    adj = graph(m)
    paths = path_counts(adj)
    assert paths[-1] == 0
    closed = [adj[v] | (1 << v) for v in V]
    moves = [[u for u in V if closed[v] & (1 << u)] for v in V]
    wins = []
    if m in survivors:
        print(f"Mask {m:#06x}, ordered induced-path counts P1..P6: {paths}")
    for k in (1, 2, 3):
        hist = solve(k, closed, moves)
        wins.append(bool(np.any(hist[-1] == 0)))
        if m in survivors and k in (2, 3):
            detail(k, closed, moves, hist)
    print(f"{m:#06x}: cop number", wins.index(True)+1 if any(wins) else 4,
          "(cop-win for 1,2,3:", wins, ")")
```
