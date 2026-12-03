```python
from itertools import combinations

def reaches_all(rows, live):
    todo = seen = live & -live
    while todo and seen != live:
        bit = todo & -todo
        new = rows[bit.bit_length() - 1] & live & ~seen
        todo = (todo ^ bit) | new
        seen |= new
    return seen == live

def test(k):
    m = k + 1
    n = 2 * m
    A, B = range(m), range(m, n)  # a_i=i, b_i=m+i
    E = {(u, v) for bank in (A, B) for u in bank for v in bank if u != v}
    for i in range(1, m):
        j = max(0, i - 2)
        E.remove((0, i))
        E.remove((m+i, m+j))
        E.update(((m+i, i), (i, m+j)))
    E.update((0, v) for v in B)

    out = [sum(1 << v for u, v in E if u == x) for x in range(n)]
    inc = [sum(1 << u for u, v in E if v == x) for x in range(n)]
    deg = [(inc[x].bit_count(), out[x].bit_count()) for x in range(n)]
    J = deg.count((k, k))
    assert deg == [(k, k+1)] * m + [(k+1, k)] * m

    full = (1 << n) - 1
    live_sets = [full ^ sum(1 << x for x in S)
                 for s in range(k) for S in combinations(range(n), s)]
    def strong(live):
        return reaches_all(out, live) and reaches_all(inc, live)

    assert all(strong(live) for live in live_sets), ("intact failure", k)
    H = {(u, v) for u, v in E if deg[u][1] > k and deg[v][0] > k}
    matchings = [set(M) for M in combinations(sorted(H), k)
                 if len({u for u, v in M}) == len({v for u, v in M}) == k]
    compulsory = set.intersection(*matchings)

    blockers, removable = {}, set()
    for u, v in sorted(E):
        out[u] ^= 1 << v
        inc[v] ^= 1 << u
        if deg[u][1] == k:
            S = out[u]
        elif deg[v][0] == k:
            S = inc[v]
        else:
            S = next((full ^ live for live in live_sets if not strong(live)), None)
        if S is None:
            removable.add((u, v))
        else:
            assert S.bit_count() < k and not strong(full ^ S)
            blockers[u, v] = S
        out[u] ^= 1 << v
        inc[v] ^= 1 << u

    forced = {(i, m+i-2) for i in range(3, m)}
    assert compulsory == forced == H - removable
    assert removable == H - forced
    for u, v in forced:
        S = {0} | ({m+j for j in range(k-1)} - {v})
        crossing = {(x, y) for x, y in E if x in A and x not in S
                    and y in B and y not in S}
        assert len(S) == k-1 and crossing == {(u, v)}

    print(k, n, len(E), len(live_sets), J, len(H), len(matchings),
          len(compulsory), len(blockers), len(removable), flush=True)
    if k == 3:
        print("k=3 row masks:", out)
        print("k=3 removable arcs:", sorted(removable))
        print("k=3 critical heavy arc and blocker:",
              [(e, [x for x in range(n) if blockers[e] >> x & 1])
               for e in sorted(forced)])

print("k n arcs intact_deletions_passed J heavy k_matchings compulsory critical removable")
for k in range(3, 9):
    test(k)
```
