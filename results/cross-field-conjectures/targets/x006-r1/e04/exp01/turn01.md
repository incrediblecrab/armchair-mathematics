```python
from functools import lru_cache
from itertools import permutations
from time import monotonic

# Letter 0,1,2: good with the indicated high row (zero-based).
# Letter 3,4,5: chore with high row letter-3.
COL = tuple(tuple((1 if k < 3 else -1) * (1 + (i == k % 3))
                  for i in range(3)) for k in range(6))
PERM = tuple(permutations(range(3)))
W = 16
MASK = (1 << W) - 1
ROW = (1 << (2 * W)) - 1
GUARD = sum(1 << (W*j + W-1) for j in range(6))

def pack(rows):
    return sum(r << (2*W*i) for i, r in enumerate(rows))

def unpack(s):
    return tuple((s >> (2*W*i)) & ROW for i in range(3))

@lru_cache(None)
def rowstep(row, u, owned):
    x, r = row & MASK, row >> W  # x = 6-D
    x += (2 if owned else -1) * u
    r = max(r, -u if owned else u)
    if x < 6 - 3*r:
        return None
    assert 0 <= x < (1 << (W-1)) and 0 <= r <= 2
    return x | (r << W)

@lru_cache(maxsize=50000)
def successors(s, k):
    rows = unpack(s)
    inside = [rowstep(row, u, True) for row, u in zip(rows, COL[k])]
    outside = [rowstep(row, u, False) for row, u in zip(rows, COL[k])]
    out = []
    for j in range(3):
        q = outside.copy()
        q[j] = inside[j]
        if None not in q:
            out.append(pack(q))
    return tuple(out)

def skyline(points):
    # A dominator cannot sort below its dominated point. Guard bits make
    # the six unsigned coordinate comparisons independent, without borrows.
    kept, guarded = [], []
    for p in sorted(points, reverse=True):
        if not any(((g-p) & GUARD) == GUARD for g in guarded):
            kept.append(p)
            guarded.append(p + GUARD)
    return tuple(kept)

def orbit(F):
    rows = [unpack(s) for s in F]
    return {tuple(sorted((pack(q[i] for i in perm) for q in rows),
                         reverse=True)) for perm in PERM}

def partition_check(word):
    # Independent verifier: no deficit-state transitions or dominance.
    m = len(word)
    full = (1 << m) - 1
    menus = []
    for i in range(3):
        vals = [COL[k][i] for k in word]
        menu = set()
        for mask in range(1 << m):
            total = own = repair = 0
            for t, u in enumerate(vals):
                total += u
                if mask & (1 << t):
                    own += u
                    repair = max(repair, -u)
                else:
                    repair = max(repair, u)
                if 3*(own + repair) < total:
                    break
            else:
                menu.add(mask)
        menus.append(menu)
    unions = {a | b for a in menus[0] for b in menus[1] if not a & b}
    feasible = any((full ^ u) in menus[2] for u in unions)
    print("letters", list(word), "utility rows",
          [[COL[k][i] for k in word] for i in range(3)])
    print("passing masks per row", list(map(len, menus)),
          "disjoint two-row unions", len(unions), "full partition", feasible)
    assert not feasible

def search():
    start = monotonic()
    root = (pack((6, 6, 6)),)
    layer = [((), root)]
    # A previously retained word, even if not an ancestor, is a valid
    # reference: a suffix killing the new frontier kills the reference
    # after relabeling. Earlier BFS representatives break equal-depth ties.
    refs = [root]
    seen_refs = {root}
    depth = 0
    while layer:
        nxt = []
        tested = pruned = largest = 0
        for word, F in layer:
            for k in range(6):
                if monotonic() - start > 240 or len(seen_refs) > 40000:
                    print("CUTOFF, not closure; complete through depth", depth,
                          "next-depth children tested", tested, "kept", len(nxt),
                          "indexed labeled frontiers", len(seen_refs))
                    return
                tested += 1
                C = skyline({q for s in F for q in successors(s, k)})
                if not C:
                    print("EMPTY at depth", depth+1)
                    partition_check(word + (k,))
                    return
                largest = max(largest, len(C))
                gs = tuple(q + GUARD for q in C)
                memo = {}
                def covered(p):
                    if p not in memo:
                        memo[p] = any(((g-p) & GUARD) == GUARD for g in gs)
                    return memo[p]
                if any(all(covered(p) for p in P) for P in refs):
                    pruned += 1
                    continue
                nxt.append((word + (k,), C))
                fresh = orbit(C) - seen_refs
                refs.extend(sorted(fresh))
                seen_refs.update(fresh)
        depth += 1
        print("depth", depth, "tested", tested, "subsumed", pruned,
              "retained", len(nxt), "max child skyline", largest,
              "labeled references", len(seen_refs), flush=True)
        layer = nxt
    print("CLOSED: every finite word on the six columns has a fair history.")

search()
```
