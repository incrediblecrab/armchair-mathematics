```python
from itertools import permutations, combinations
from collections import Counter, defaultdict

def swap(r, h):
    return r[:h] + (r[h+1], r[h]) + r[h+2:]

def edge(src, dst):
    a = 0 if src[0] != dst[0] else 1
    assert src[1-a] == dst[1-a]
    r, s = src[a], src[1-a]
    h = next(i for i in range(len(r)) if r[i] != dst[a][i])
    assert swap(r, h) == dst[a]
    x, y = r[h:h+2]
    pair = tuple(sorted((x, y)))
    U = frozenset(r[:h]) | frozenset(s[:min(s.index(x), s.index(y))])
    canon = r if x < y else dst[a]
    residual = (tuple(i for i in canon if i not in U),
                tuple(i for i in s if i not in U))
    return a, pair, x < y, U, residual

def first_possible(states, edges, picker):
    # Immediately before the earliest pick differing across the six profiles,
    # no marked item has been taken: its own swap must still change a pick.
    # An unmarked item cannot be top in only some profiles, since no swap
    # changes any comparison involving it. So each pick here is top projected.
    tops = [p[picker][0] for p in states]
    if len(set(tops)) == 1:
        return False
    for i, (a, pair, _, _, _) in enumerate(edges):
        x, y = tops[i], tops[(i+1) % 6]
        if x == y:
            if x in pair:
                return False
        else:
            assert picker == a and tuple(sorted((x, y))) == pair
            # If the other picker ranks an outsider above both, she takes
            # the same outsider and the mover then takes the other pair
            # member. The two allocations would be identical.
            if states[i][1-picker][0] not in pair:
                return False
    return True

def reject(edges):
    # For ANY use of the same unordered item pair, even by the other
    # agent, the unmarked part of the removed union U is identical.
    # Full |U| is even for an active first-agent swap and odd for an
    # active second-agent swap. Exchanging agent roles flips both parities.
    seen, by_mover = {}, {}
    for a, pair, orient, U, residual in edges:
        p = (len(U) & 1) ^ a
        if pair in seen and seen[pair][0] != p:
            return ("same-mover turn conflict" if seen[pair][1] == a
                    else "cross-mover turn conflict")
        seen[pair] = p, a
        key = a, pair
        if key in by_mover:
            oldorient, oldU, oldres = by_mover[key]
            assert orient != oldorient
            # Equality on the projection implies equality of the FULL
            # residual rankings: every comparison with an unmarked item
            # is fixed, as is its membership in U for this pair.
            if (U, residual) == (oldU, oldres):
                return "opposite row gains" if a == 0 else "opposite column gains"
        by_mover[key] = orient, U, residual
    return "unresolved"

stats = defaultdict(Counter)
raw = defaultdict(Counter)
left = []
for m in range(3, 7):
    M = tuple(range(m))
    for j, k in combinations(range(m-1), 2):
        touched = set(M[j:j+2] + M[k:k+2])
        P, Q = swap(M, j), swap(M, k)
        for A in permutations(M):
            for h in range(m-1):
                if len(touched | set(A[h:h+2])) != m:
                    continue
                A1 = swap(A, h)
                for case in ("same", "commuting"):
                    if case == "commuting" and k-j < 2:
                        continue
                    N = M if case == "same" else swap(P, k)
                    states = ((A, P), (A, M), (A, Q), (A1, Q), (A1, N), (A1, P))
                    edges = [edge(s, states[(i+1) % 6]) for i, s in enumerate(states)]
                    reason = reject(edges)
                    raw[case][reason] += 1
                    for first in (0, 1):
                        if first_possible(states, edges, first):
                            stats[case, first][reason] += 1
                            if reason == "unresolved":
                                left.append((case, first, A, h, M, j, k))

print("All marked layouts before earliest-pick filter:")
for case, c in sorted(raw.items()):
    print(case, sum(c.values()), dict(c))
print("After filter (first differing picker 0=row, 1=column, not RR agent ID):")
for key, c in sorted(stats.items()):
    print(key, sum(c.values()), dict(c))
print("Unresolved:", len(left), left[:5])
```
