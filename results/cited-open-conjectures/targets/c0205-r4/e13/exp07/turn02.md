```python
from itertools import combinations
from functools import cache
from collections import Counter
import numpy as np
from scipy.optimize import linear_sum_assignment

# Independent enumeration: fix column 0 as the unique degree-six column.
# Bit position T in each large integer represents that literal subset of rows.
V = range(16)
U = (1 << 16) - 1
sub = np.arange(1 << 16, dtype=np.uint32)
size = np.fromiter((t.bit_count() for t in range(1 << 16)), dtype=np.int8)
def pack(x):
    return int.from_bytes(np.packbits(x, bitorder="little").tobytes(), "little")

domain = pack((size >= 1) & (size <= 13))
threshold = [pack(((13 - size) >> j) & 1) for j in range(5)]
zero_at = [domain & ~x for x in threshold]
hit = [pack((sub >> r) & 1) for r in V]
allsets = (1 << (1 << 16)) - 1

@cache
def miss(mask):
    if not mask:
        return allsets
    b = mask & -mask
    return miss(mask ^ b) & ~hit[b.bit_length()-1]

@cache
def unique_hits(mask):
    return [(r, hit[r] & miss(mask ^ (1 << r))) for r in V if mask >> r & 1]

def tight_sets(cols):
    # Count absent columns simultaneously on all 65,536 subsets.
    level = [miss(c) for c in cols]
    digits = []
    while level:
        carry = []
        while len(level) >= 3:
            a, b, c = level.pop(), level.pop(), level.pop()
            s = a ^ b
            carry.append((a & b) | (s & c))
            level.append(s ^ c)
        if len(level) == 2:
            a, b = level
            digits.append(a ^ b)
            carry.append(a & b)
        else:
            digits.append(level[0])
        level = carry
    eq = domain
    for j in range(4, -1, -1):
        if eq & digits[j] & zero_at[j]:
            return None
        eq &= ~(digits[j] ^ threshold[j])
    return eq

profile = expanded = admissible = 0
hist, residual = Counter(), Counter()
best = None
for ds in combinations(V, 2):
    rest = [s for s in V if s not in ds]
    for os in combinations(rest, 2):
        starts = [s for s in V for _ in range(1 + (s in ds) - (s in os))]
        opts = []
        for c in V:
            base = sum(1 << r for r,s in enumerate(starts) if (c-s)%16 < 4)
            end = [r for r,s in enumerate(starts) if (c-s)%16 == 4]
            opts.append({})
            for d in ((6,) if c == 0 else (4,5)):
                nlong = d - base.bit_count()
                if 0 <= nlong <= len(end):
                    # Within a repeated start put short rows first.
                    opts[-1][d] = base | sum(1 << r for r in end[len(end)-nlong:])
        if not all(opts):
            continue
        fixed = sum(list(o) == [4] for o in opts)
        flex = [c for c in V if len(opts[c]) == 2]
        if not 0 <= 8-fixed <= len(flex):
            continue
        default = [o[max(o)] for o in opts]
        for shortcols in combinations(flex, 8-fixed):
            cols = default.copy()
            for c in shortcols:
                cols[c] = opts[c][4]
            profile += 1
            eq = tight_sets(cols)
            if eq is None:
                continue
            expanded += 1
            lens = [4 + ((cols[(s+4)%16] >> r) & 1) for r,s in enumerate(starts)]
            assert sum(lens) == 73
            cost = np.full((16,16), 99, dtype=np.int16)
            forced = []
            for c, mask in enumerate(cols):
                for r, exactly_r in unique_hits(mask):
                    marked = bool(eq & exactly_r)
                    if not marked:
                        forced.append((r,c))
                        assert lens[r] == 5 and mask.bit_count() > 4
                    if lens[r] == 5 or mask.bit_count() > 4:
                        cost[r,c] = 0 if marked else -1
            hist[len(forced)] += 1
            rr, cc = linear_sum_assignment(cost)
            vals = cost[rr,cc]
            if max(vals) == 99:
                continue
            admissible += 1
            left = len(forced) + int(sum(vals))
            residual[left] += 1
            if best is None or left < best[0]:
                best = (left, starts.copy(), lens, list(map(int,cc)), forced)

print("degree / expansion / expansion and a no-low-low matching:", profile, expanded, admissible)
print("literal subset unmarked histogram:", sorted(hist.items()))
print("minimum dispensable arcs over allowed diagonals, histogram:", sorted(residual.items()))
if best is not None:
    left, starts, lens, M, forced = best
    inv = {c:r for r,c in enumerate(M)}
    adj = [sum(1 << inv[(s+j)%16] for j in range(lens[r]) if (s+j)%16 != M[r])
           for r,s in enumerate(starts)]
    def reach(rows, src, alive):
        seen = todo = 1 << src
        while todo:
            b = todo & -todo
            new = rows[b.bit_length()-1] & alive & ~seen
            todo = (todo ^ b) | new
            seen |= new
        return seen
    alive_sets = [U ^ sum(1 << r for r in S)
                  for k in range(3) for S in combinations(V,k)]
    assert all(reach(adj, r, a) == a for a in alive_sets for r in V if a >> r & 1)
    dispensable = []
    for r in V:
        for v in V:
            if not (adj[r] >> v & 1):
                continue
            g = adj.copy()
            g[r] ^= 1 << v
            if all(reach(g,r,a) >> v & 1 for a in alive_sets if a >> r & a >> v & 1):
                dispensable.append((r,v))
    assert set(dispensable) == {(r,inv[c]) for r,c in forced if c != M[r]}
    assert len(dispensable) == left
    print("best near miss: starts, lengths, matched columns:", starts, lens, M)
    print("replay: deletion sets, arcs, critical, dispensable:",
          len(alive_sets), sum(x.bit_count() for x in adj), 57-left, left)
    print("dispensable arcs (zero-based row vertices):", dispensable)
```
