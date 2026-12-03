```python
from itertools import combinations
from collections import Counter

def build(k, t):
    V = [(i, bank, j) for i in range(1, t + 1) for bank in "AB"
         for j in range(0 if i == 1 else 1, k + 1)]
    idx = {v: x for x, v in enumerate(V)}
    def arc(i, b, j, s, c, l):
        return idx[i, b, j], idx[s, c, l]
    base, seams, caps = set(), {}, set()
    for i, b, j in V:
        for l in range(0 if i == 1 else 1, k + 1):
            if l != j and not (i == 1 and j > 0 and l == 1 + j % k):
                base.add(arc(i, b, j, i, b, l))
        if b == "B" and j > 0:
            base.add(arc(i, b, j, i, "A", j))
        if b == "A" and j > 0:
            for s in (i - 1, i + 1):
                if 1 <= s <= t:
                    e = arc(i, b, j, s, "B", j)
                    seams[e] = tuple(idx[i, b, l] for l in range(1, k + 1) if l != j)
                    base.add(e)
    caps.update(arc(1, "A", j, 1, "B", (j + 1) % (k + 1)) for j in range(k + 1))
    caps.update(arc(t, "A", j, t, "B", j) for j in range(1, k + 1))
    return V, base, seams, caps

def rows(n, arcs):
    out, inc = [0] * n, [0] * n
    for u, v in arcs:
        out[u] |= 1 << v
        inc[v] |= 1 << u
    return out, inc

def reach(adj, alive, start):
    seen = todo = start
    while todo:
        b = todo & -todo
        new = adj[b.bit_length() - 1] & alive & ~seen
        todo = (todo ^ b) | new
        seen |= new
    return seen

def deletion_test(n, k, arcs):
    out, inc = rows(n, arcs)
    universe = (1 << n) - 1
    count = 0
    for d in range(k):
        for S in combinations(range(n), d):
            alive = universe ^ sum(1 << x for x in S)
            start = alive & -alive
            count += 1
            if reach(out, alive, start) != alive or reach(inc, alive, start) != alive:
                return count, S
    return count, None

def test(k, t):
    V, base, seams, caps = build(k, t)
    n = len(V)
    full = base | caps
    checks, fail = deletion_test(n, k, base)
    assert fail is None, ("base not strong", k, t, fail)
    out, inc = rows(n, full)
    do = [r.bit_count() for r in out]
    di = [r.bit_count() for r in inc]
    heavy = {(u, v) for u, v in full if do[u] > k and di[v] > k}
    q = sum(do[u] == di[v] == k for u, v in full)
    H = [0] * n
    for u, v in heavy:
        H[u] |= 1 << v
        H[v] |= 1 << u
    universe = (1 << n) - 1
    ends = [V[x] for x in range(n) if H[x].bit_count() == 1]
    assert (reach(H, universe, 1) == universe and max(r.bit_count() for r in H) == 2
            and ends == [(1, "A", 0), (1, "B", 0)]), ("not the claimed path", ends)

    # Check every original arc's blocker with all end additions present simultaneously.
    for u, v in sorted(base):
        if (u, v) in seams:
            S = sum(1 << x for x in seams[u, v])
        elif do[u] == k:
            S = out[u] ^ (1 << v)
        elif di[v] == k:
            S = inc[v] ^ (1 << u)
        else:
            raise AssertionError(("unaccounted original arc", V[u], V[v]))
        assert S.bit_count() == k - 1 and not S & ((1 << u) | (1 << v))
        out[u] ^= 1 << v
        assert not reach(out, universe ^ S, 1 << u) & (1 << v), ("failed blocker", k, t, u, v)
        out[u] ^= 1 << v

    # These two envelope checks classify removability for every subset:
    # each retained cap can be removed while keeping base; every base blocker persists.
    profile = Counter()
    for z in range(len(caps) + 1):
        for retained in combinations(sorted(caps), z):
            a, b = rows(n, base.union(retained))
            joints = sum(x.bit_count() == y.bit_count() == k for x, y in zip(a, b))
            profile[z, joints] += 1
    assert all(j == 2 * (2*k + 1 - z) for z, j in profile), profile

    print(f"k={k} t={t} n={n} base_deletions_passed={checks} "
          f"full_arcs={len(full)} excess={len(full)-k*n} q={q} h={len(heavy)} "
          f"critical_heavy={len(heavy & base)} critical_total={len(base)} "
          f"removable={len(caps)} cap_subsets={sum(profile.values())}", flush=True)
    if (k, t) == (3, 3):
        direct = {e for e in full if deletion_test(n, k, full - {e})[1] is None}
        assert direct == caps, ("direct classification differs", direct ^ caps)
        print("full row masks (layer, then A/B, then increasing label):", out)
        print("directly removable:", sorted(direct))
        print("full (indegree,outdegree) histogram:", sorted(Counter(zip(di, do)).items()))
        print("(retained,joints):multiplicity:", sorted(profile.items()), flush=True)

for k, t in [(3, 3), (3, 4), (3, 8), (3, 16), (4, 3), (4, 5), (5, 3)]:
    test(k, t)
```
