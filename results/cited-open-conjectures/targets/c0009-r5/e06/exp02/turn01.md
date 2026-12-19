```python
from itertools import combinations, pairwise
from functools import cache
from pysat.solvers import Minisat22

N, K = 32, 14
V = range(N)
tri = [(-x, -y, -(x ^ y)) for x, y in combinations(range(1, N), 2)
       if y < (x ^ y)]
hyp = [tuple(x for x in range(1, N) if (x & h).bit_count() % 2 == 0)
       for h in range(1, N)]
assert (len(tri), len(hyp)) == (155, 31) and all(len(c) == 15 for c in hyp)
base = tri + hyp
rank = tuple(t for i in range(K // 2) for t in (i, K - 1 - i))

def interval_search(p, D):
    # row[i]: longest path starting low at i; col[j]: starting high at j.
    # Before processing [i,j], these use only strictly shorter intervals.
    row = [(i,) for i in V]
    col = row.copy()
    longest = [1, 1]
    cuts = {}
    for gap in range(1, N):
        for i in range(N - gap):
            j = i + gap
            if (p[i] ^ p[j]) in D:
                continue
            forward, reflected = (i,) + col[j], (j,) + row[i]
            if len(forward) > len(row[i]):
                row[i] = forward
            if len(reflected) > len(col[j]):
                col[j] = reflected
            for side, path in enumerate((forward, reflected)):
                longest[side] = max(longest[side], len(path))
                if len(path) >= K:
                    w = path[:K]
                    clause = tuple(sorted({p[a] ^ p[b] for a, b in pairwise(w)}))
                    if clause not in cuts:
                        s = sorted(w, reverse=bool(side))
                        assert w == tuple(s[t] for t in rank)
                        assert D.isdisjoint(clause)
                        cuts[clause] = (side, sum(1 << x for x in w))
    return tuple(longest), cuts

def independent_counts(p, D):
    blue = [[(u ^ v) in D for v in p] for u in p]

    @cache
    def inward(i, j, last_high, left):
        if left == 0:
            return 1
        if j - i - 1 < left:
            return 0
        if last_high:
            return sum(inward(k, j, False, left - 1) for k in range(i + 1, j)
                       if not blue[j][k])
        return sum(inward(i, k, True, left - 1) for k in range(i + 1, j)
                   if not blue[i][k])

    red = tuple(sum(inward(i, j, last_high, K - 2)
                    for i, j in combinations(V, 2) if not blue[i][j])
                for last_high in (True, False))
    triangles = sum(blue[i][j] and blue[j][k] and blue[i][k]
                    for i, j, k in combinations(V, 3))
    return (*red, triangles)

def search(label, p):
    assert sorted(p) == list(V)
    rounds, witnesses, best = 0, {}, None
    with Minisat22(bootstrap_with=base) as sat:
        while sat.solve():
            D = {x for x in sat.get_model() if x > 0}
            rounds += 1
            L, cuts = interval_search(p, D)
            key = (max(L), sum(L), L, tuple(sorted(D)))
            if best is None or key < best:
                best = key
            if not cuts:
                counts = independent_counts(p, D)
                assert max(L) < K and counts == (0, 0, 0)
                print(label, "AVOIDING", "order", p, "D", sorted(D),
                      "longest", L, "counts(F,R,triangle)", counts, flush=True)
                return
            chosen = []
            for c in sorted(cuts, key=lambda t: (len(t), t)):
                if any(s.issubset(c) for s in chosen):
                    continue
                assert c not in witnesses
                sat.add_clause(c)
                witnesses[c] = cuts[c]
                chosen.append(set(c))
                if len(chosen) == 16:
                    break
    _, _, L, d = best
    counts = independent_counts(p, set(d))
    assert counts[2] == 0 and all(bool(n) == (l >= K) for n, l in zip(counts, L))
    print(label, "UNSAT", "models separated", rounds, "path clauses", len(witnesses),
          "best sampled D", d, "longest", L, "counts(F,R,triangle)", counts, flush=True)

    # Extract a replayable UNSAT certificate: each integer encodes one
    # 14-subset in bits 0..31, with bit 32 selecting the reflected path.
    items = list(witnesses.items())
    tags = list(range(N, N + len(items)))
    with Minisat22(bootstrap_with=base) as audit:
        for tag, (c, _) in zip(tags, items):
            audit.add_clause([-tag, *c])
        assert not audit.solve(assumptions=tags)
        core = sorted(audit.get_core())
        for t in tuple(core):
            trial = [u for u in core if u != t]
            if not audit.solve(assumptions=trial):
                core = trial
    cert = []
    replay = []
    for t in core:
        c, (side, support) = items[t - N]
        code = (side << N) | support
        s = sorted((i for i in V if code & (1 << i)), reverse=bool(code >> N))
        w = [s[r] for r in rank]
        actual = sorted({p[i] ^ p[j] for i, j in pairwise(w)})
        assert len(s) == K and tuple(actual) == c
        replay.append(actual)
        cert.append(format(code, "x"))
    with Minisat22(bootstrap_with=base + replay) as check:
        assert not check.solve()
    print(label, "verified core size", len(cert), "hex supports", " ".join(cert), flush=True)

search("integer", list(V))
search("twisted", [x ^ 8 if x % 4 == 3 else x for x in V])
```
