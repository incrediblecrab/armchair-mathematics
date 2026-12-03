```python
from itertools import combinations
from collections import Counter

V = range(18)
I = range(10)
F = (1 << 18) - 1
parent = (0, 0, 1, 2, 3, 5, 5, 6, 7, 8)
roots = (0, 5)

def bits(xs):
    return sum(1 << x for x in xs)

def members(m):
    while m:
        b = m & -m
        yield b.bit_length() - 1
        m ^= b

deletions = [0] + [1 << i for i in V] + [bits(d) for d in combinations(V, 2)]
assert len(deletions) == 172

# Precompute out-neighborhood unions on three six-vertex chunks. All
# reachability tests below are on actual adjacency, not fragment budgets.
def tables(g):
    out = []
    for offset in (0, 6, 12):
        t = [0] * 64
        for m in range(1, 64):
            b = m & -m
            t[m] = t[m ^ b] | g[offset + b.bit_length() - 1]
        out.append(t)
    return out

def closure(seen, live, tab):
    a, b, c = tab
    while True:
        nxt = seen | (live & (a[seen & 63] | b[(seen >> 6) & 63] | c[seen >> 12]))
        if nxt == seen:
            return seen
        seen = nxt

def fillings(group, rowneed, colneed):
    # Enumerate by columns, independently of the earlier row enumeration.
    rows = {i: 0 for i in group}
    left = {i: rowneed[i] for i in group}
    def gen(k):
        if k == len(group):
            if not any(left.values()):
                yield tuple(rows[i] for i in group)
            return
        j = group[k]
        opts = [i for i in group if i != j and left[i]]
        if not 0 <= colneed[j] <= len(opts):
            return
        for senders in combinations(opts, colneed[j]):
            for i in senders:
                rows[i] |= 1 << j
                left[i] -= 1
            if all(left[i] <= len(group)-k-1-int(i in group[k+1:]) for i in group):
                yield from gen(k+1)
            for i in senders:
                rows[i] ^= 1 << j
                left[i] += 1
    return list(gen(0))

failcounts, critcounts, critpatterns, rolecounts = Counter(), Counter(), Counter(), Counter()
nstage = Counter()
for term in combinations((1, 2, 3, 4, 6, 7, 8, 9), 2):
    O = tuple(i for i in I if i not in term)
    p = tuple(i if i in term else 10 + O.index(i) for i in I)
    tau = [None] * 18
    for i in I:
        tau[i], tau[p[i]] = p[i], i
    H = {(u, v) for i, j in enumerate(parent) for u, v in ((i, p[j]), (j, p[i]))}
    base = [bits(v for u, v in H if u == i) for i in V]
    need = [4 - base[i].bit_count() for i in I]
    reps = [(i, p[parent[i]]) for i in I]
    tm = bits(term)
    free = tuple(i for i in O if i not in roots)
    for m in range(64):
        qa = tuple(sorted((0,) + tuple(i for k, i in enumerate(free) if m >> k & 1)))
        qb = tuple(i for i in O if i not in qa)
        A = bits(qa) | bits(p[i] for i in qb)
        B = F ^ tm ^ A
        exceptions = {(0, p[0]), (5, p[5])}
        if any((u, v) not in exceptions and
               ((A >> u & B >> v & 1) or (B >> u & A >> v & 1)) for u, v in H):
            continue
        nstage["compatible heavy placement"] += 1
        s, t = term
        termrows = []
        for js in combinations(O, need[s]):
            for jt in combinations(O, need[t]):
                ns, nt = bits(js), bits(jt)
                union = ns | nt | base[s] | base[t]
                if (union & A).bit_count() <= 2 and (union & B).bit_count() <= 2:
                    termrows.append((ns, nt))
        if termrows:
            nstage["terminal union passes"] += 1
        for ns, nt in termrows:
            for a in qa:
                for b in qb:
                    col = {j: 3 - int(j in (a, b)) - (ns >> j & 1) - (nt >> j & 1) for j in O}
                    ma, mb = fillings(qa, need, col), fillings(qb, need, col)
                    for ra in ma:
                        for rb in mb:
                            g = base.copy()
                            g[p[a]] |= 1 << b
                            g[p[b]] |= 1 << a
                            N = {s: ns, t: nt} | dict(zip(qa, ra)) | dict(zip(qb, rb))
                            for i, row in N.items():
                                g[i] |= row
                                for j in members(row):
                                    g[p[j]] |= 1 << p[i]
                            rg = [bits(u for u in V if g[u] >> v & 1) for v in V]
                            assert all(g[i].bit_count() == (4 if i in I else 3) and
                                       rg[i].bit_count() == (3 if i in O else 4) and
                                       not (g[i] >> i & 1) for i in V)
                            assert all(rg[tau[i]] == bits(tau[j] for j in members(g[i])) for i in V)
                            rolecounts[term, qa] += 1
                            fw, bw = tables(g), tables(rg)
                            failures = 0
                            for d in deletions:
                                live = F ^ d
                                r = live & -live
                                if closure(r, live, fw) != live or closure(r, live, bw) != live:
                                    failures += 1
                            failcounts[failures] += 1
                            if failures:
                                continue

                            critical = []
                            cuts = {}
                            for i, (u, v) in enumerate(reps):
                                ub, vb = 1 << u, 1 << v
                                for d in deletions:
                                    if d & (ub | vb):
                                        continue
                                    # An alternative simple u->v path never
                                    # revisits u. Start at its other successors.
                                    live = F ^ (d | ub)
                                    x = closure(g[u] & live & ~vb, live, fw)
                                    if not (x & vb):
                                        critical.append(i)
                                        cuts[u, v] = d
                                        cuts[tau[v], tau[u]] = bits(tau[z] for z in members(d))
                                        break
                            h = sum(1 if i in roots else 2 for i in critical)
                            critcounts[h] += 1
                            critpatterns[tuple(critical)] += 1
                            if h == 18:
                                E = [(u, v) for u in V for v in members(g[u])]
                                for u, v in E:
                                    if (u, v) not in cuts:
                                        if g[u].bit_count() == 3:
                                            cuts[u, v] = g[u] ^ (1 << v)
                                        else:
                                            assert rg[v].bit_count() == 3
                                            cuts[u, v] = rg[v] ^ (1 << u)
                                assert len(cuts) == len(E) == 64
                                print("COUNTEREXAMPLE:", E)
                                print("SC deletions:", len(deletions), "critical separators:",
                                      {e: tuple(members(d)) for e, d in cuts.items()})
                                raise SystemExit
print("placement filters:", dict(nstage))
print("nonempty role orbits/completions:", len(rolecounts), sum(rolecounts.values()))
print("number of failed SC deletions -> graphs:", sorted(failcounts.items()))
print("actually critical heavy arcs -> strongly 3-connected graphs:", sorted(critcounts.items()))
print("critical path indices -> strongly 3-connected graphs:", sorted(critpatterns.items()))
assert sum(rolecounts.values()) == 5248 == sum(failcounts.values())
assert sum(critcounts.values()) == failcounts[0]
```
