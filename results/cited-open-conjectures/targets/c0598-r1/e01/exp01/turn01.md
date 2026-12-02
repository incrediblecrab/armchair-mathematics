```python
from itertools import combinations
from collections import Counter
import numpy as np

V = range(42)  # 0..20 = P_i; 21..41 = L_i
ALL = (1 << 42) - 1
S = {0, 1, 4, 14, 16}

def orbits(domain, multipliers):
    left = set(domain)
    out = []
    while left:
        a = min(left)
        o = {a*b % 21 for b in multipliers}
        assert o <= left
        out.append(o)
        left -= o
    return out

inner = orbits(range(1, 21), (1, 4, 16, -1, -4, -16))
cross = orbits(set(range(21)) - S, (1, 4, 16))
assert (len(inner), len(cross)) == (4, 6)

def selected(mask, groups):
    return set().union(*(o for i, o in enumerate(groups) if mask >> i & 1))

def rows(diffs, sign, offset):
    return [sum(1 << (offset + (i + sign*d) % 21) for d in diffs)
            for i in range(21)]

inside = [rows(selected(m, inner), 1, 0) for m in range(16)]
across = [(rows(S | selected(m, cross), -1, 21),
           rows(S | selected(m, cross), 1, 0)) for m in range(64)]

def graph(m):
    p, l = inside[m & 15], inside[(m >> 4) & 15]
    pl, lp = across[m >> 8]
    return [x | y for x, y in zip(p, pl)] + [(x << 21) | y for x, y in zip(l, lp)]

# With the start fixed at index zero, multiplication by 4 still acts on
# the second vertex. Later DFS levels use all admissible neighbors.
index_reps = [min(o) for o in orbits(range(21), (1, 4, 16))]
second_reps = sum(1 << (off+i) for off in (0, 21) for i in index_reps)

def has_p7(A):
    def extend(v, free, left):
        nxt = free & A[v]
        if left == 1:
            return bool(nxt)
        free &= ~A[v]
        while nxt:
            b = nxt & -nxt
            nxt ^= b
            if extend(b.bit_length()-1, free, left-1):
                return True
        return False

    for r in (0, 21):
        free = ALL & ~((1 << r) | A[r])
        seconds = second_reps & A[r]
        while seconds:
            b = seconds & -seconds
            seconds ^= b
            if extend(b.bit_length()-1, free, 5):
                return True
    return False

# For global domination, translate a point cop to P_0 if possible,
# otherwise a line cop to L_0. Keep one representative under the
# remaining choices of anchor and multiplier.
def canonical(D):
    anchors = [x for x in D if x < 21] or list(D)
    return min(tuple(sorted(21*(x//21) + (h*(x-a)) % 21 for x in D))
               for a in anchors for h in (1, 4, 16))

dom_reps = []
for k in range(1, 5):
    reps = {canonical((a,) + tail)
            for a in (0, 21)
            for tail in combinations(range(a+1, 42), k-1)}
    dom_reps.append(np.array(sorted(reps), dtype=np.intp).T.copy())

def dominating_set(H):
    h = np.array(H, dtype=np.uint64)
    for ids in dom_reps:
        covered = h[ids[0]]
        for row in ids[1:]:
            covered |= h[row]
        hit = np.flatnonzero(covered == ALL)
        if hit.size:
            return tuple(map(int, ids[:, hit[0]]))
    return None

def local_cover(H, r):
    # Cover N[r] using only cops distinct from r. Duplicate or contained
    # coverage sets may be replaced by an inclusion-maximal one.
    target = H[r]
    by_mask = {H[x] & target: x for x in V if x != r and H[x] & target}
    opts = []
    for z in sorted(by_mask, key=int.bit_count, reverse=True):
        if not any(z & ~w == 0 for w in opts):
            opts.append(z)
    pivots = [(1 << i, [z for z in opts if z >> i & 1])
              for i in V if target >> i & 1]
    pivots.sort(key=lambda t: len(t[1]))

    def solve(need, k):
        if not need:
            return ()
        if not k:
            return None
        choices = next(zs for bit, zs in pivots if need & bit)
        for z in choices:
            tail = solve(need & ~z, k-1)
            if tail is not None:
                return (by_mask[z],) + tail
        return None

    return solve(target, 4)

def closed(A):
    return [a | (1 << i) for i, a in enumerate(A)]

def union(H, D):
    z = 0
    for x in D:
        z |= H[x]
    return z

seed = graph(0)
assert all(a.bit_count() == 5 for a in seed)
path = (0, 21, 1, 22, 2, 23, 3)
assert all(bool(seed[x] >> y & 1) == (j == i+1)
           for i, x in enumerate(path) for j, y in enumerate(path) if i < j)
assert has_p7(seed) and not has_p7(graph(16383))
assert all(local_cover(closed(seed), r) is None for r in (0, 21))

free_counts, dom_counts = Counter(), Counter()
passed, undominated, examples = [], [], {}
for m in range(1 << 14):
    A = graph(m)
    if has_p7(A):
        continue
    free_counts[m.bit_count()] += 1
    H = closed(A)
    D = dominating_set(H)
    dom_counts[len(D) if D is not None else ">4"] += 1
    if D is not None:
        assert union(H, D) == ALL
        r = next(x for x in V if x not in D)
    else:
        undominated.append(m)
        for r in (0, 21):
            D = local_cover(H, r)
            if D is not None:
                break
        if D is None:
            passed.append(m)
            continue
    assert len(D) <= 4 and r not in D and H[r] & ~union(H, D) == 0
    key = "global" if union(H, D) == ALL else "local only"
    examples.setdefault(key, (hex(m), r, D, hex(H[r]), hex(union(H, D))))

print("Orbit bit order PP, LL, PL:", [[sorted(o) for o in g] for g in (inner, inner, cross)])
print("Seed: induced P7 verified; both rooted four-cop local-cover searches infeasible.")
print("Masks:", 1 << 14, "with P7:", (1 << 14)-sum(free_counts.values()),
      "P7-free:", sum(free_counts.values()), "passing both:", len(passed))
print("P7-free counts by number of added orbits:", sorted(free_counts.items()))
print("Domination numbers on P7-free masks (exact through 4):", dict(dom_counts))
print("Failed-table examples (mask, robber, cops, N[r], N[D]):", examples)
print("P7-free masks not four-dominated:", len(undominated),
      "first 40:", [hex(m) for m in undominated[:40]])
print("Passing masks:", [hex(m) for m in passed])
```
