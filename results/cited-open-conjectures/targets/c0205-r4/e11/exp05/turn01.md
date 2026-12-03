```python
from collections import Counter, defaultdict
from itertools import combinations, permutations, product

# Vertex 3*i+a is (i, (i+a-1) mod 6), a=0,1,2.
V = range(18)
col = [(v // 3 + v % 3 - 1) % 6 for v in V]
rows = [tuple(range(3*i, 3*i+3)) for i in range(6)]
orders = [[(s,m,t) for s,m,t in permutations(row)
           if col[s] % 2 == 0 and col[t] % 2 == 1] for row in rows]
pis = [p for p in permutations(range(6)) if all(i != j for i,j in enumerate(p))]
assert [len(x) for x in orders] == [2]*6 and len(pis) == 265

deletions = [sum(1 << v for v in S) for k in range(3) for S in combinations(V,k)]
assert len(deletions) == 172
ALL = (1 << len(deletions)) - 1
hit = [sum(1 << z for z,S in enumerate(deletions) if S >> v & 1) for v in V]
dead = {(u,v): hit[u] | hit[v] for u in V for v in V}
core = [(u,v) for u in V for v in V if u != v and col[u] == col[v]]
ALLPI = (1 << len(pis)) - 1

def direct(edges, heavy, full):
    """Independent check on the 18 original vertices; certificate masks are (S,X)."""
    out, inc = [0]*18, [0]*18
    assert len(edges) == len(set(edges)) == 63
    for u,v in edges:
        assert u != v
        out[u] |= 1 << v
        inc[v] |= 1 << u
    assert Counter((out[v].bit_count(), inc[v].bit_count()) for v in V) == {
        (4,3): 9, (3,4): 9}
    assert set(heavy) == {(u,v) for u,v in edges
                          if out[u].bit_count() > 3 and inc[v].bit_count() > 3}

    def reach(u, adj, S):
        seen = todo = 1 << u
        while todo:
            b = todo & -todo
            new = adj[b.bit_length()-1] & ~(seen | S)
            seen |= new
            todo = (todo ^ b) | new
        return seen

    passed = 0
    for S in deletions:
        alive = ((1 << 18)-1) ^ S
        u = (alive & -alive).bit_length()-1
        passed += reach(u,out,S) == alive and reach(u,inc,S) == alive
    W = {}
    if passed == 172:
        for u,v in edges if full else heavy:
            out[u] ^= 1 << v
            for S in deletions:
                if S & ((1 << u) | (1 << v)):
                    continue
                X = reach(u,out,S)
                if not (X >> v & 1):
                    assert [(a,b) for a,b in edges
                            if X >> a & 1 and not ((X|S) >> b & 1)] == [(u,v)]
                    W[u,v] = (S,X)
                    break
            out[u] ^= 1 << v
    return passed, W

hist = Counter()
by_kind = [Counter() for _ in range(3)]
tested = checked = 0
printed_candidate = False

for oi, order in enumerate(product(*orders)):
    src, mid, snk = zip(*order)
    row_arcs = [e for s,m,t in order for e in ((s,m),(m,t),(s,t))]
    even = [v for v in mid if col[v] % 2 == 0]
    odd = [v for v in mid if col[v] % 2 == 1]
    matches = [list(zip(even,p)) for p in permutations(odd)]
    assert len(even) == len(odd) == 3 and len(matches) == 6
    fixed = [row_arcs + M for M in matches]
    heavy = [[e for e in E if col[e[0]] % 2 == 0 and col[e[1]] % 2 == 1]
             for E in fixed]
    assert all(len(H) == 15 for H in heavy)
    index = [{e:h for h,e in enumerate(H)} for H in heavy]
    fail = [0]*6
    witness = [[0]*15 for _ in matches]

    # Every column survives every S and its survivors are bidirectionally
    # connected, even after removing a heavy arc. Thus every zero-crossing
    # cut, or cut crossed solely by a heavy arc, is a union of residual columns.
    for shore in range(1,63):
        inside = [(shore >> c) & 1 for c in col]
        def crosses(e):
            return inside[e[0]] and not inside[e[1]]

        # Group derangements by the exact set of deletions S that kill all
        # their crossing arcs. These arcs are nonheavy, so none may survive
        # in either a connectivity obstruction or a heavy-arc witness.
        rules = [[dead[t,s] if crosses((t,s)) else ALL for s in src] for t in snk]
        groups = defaultdict(int)
        for j,p in enumerate(pis):
            ok = ALL
            for i,a in enumerate(p):
                ok &= rules[i][a]
                if not ok:
                    break
            if ok:
                groups[ok] |= 1 << j
        if not groups:
            continue
        cache = {0: 0}
        def compatible(mask):
            if mask not in cache:
                cache[mask] = sum(bits for ok,bits in groups.items() if mask & ok)
            return cache[mask]

        for mi,E in enumerate(fixed):
            C = [e for e in E if crosses(e)]
            prefix = [ALL]
            for e in C:
                prefix.append(prefix[-1] & dead[e])
            fail[mi] |= compatible(prefix[-1])
            suffix = ALL
            for a in range(len(C)-1,-1,-1):
                e = C[a]
                if e in index[mi]:
                    # S kills all other fixed crossing arcs but not e.
                    sole = prefix[a] & suffix & ~dead[e]
                    witness[mi][index[mi][e]] |= compatible(sole)
                suffix &= dead[e]

    for mi,H in enumerate(heavy):
        good = ALLPI ^ fail[mi]
        tested += len(pis)
        hist["not strongly 3-connected"] += fail[mi].bit_count()
        kinds = [2 if e in matches[mi] else 0 if e in zip(src,snk) else 1 for e in H]
        assert Counter(kinds) == {0:6, 1:6, 2:3}
        for j,p in enumerate(pis):
            b = 1 << j
            found = {h for h in range(15) if witness[mi][h] & b}
            connected = bool(good & b)
            if connected:
                hist[len(found)] += 1
                for k in range(3):
                    by_kind[k][sum(kinds[h] == k for h in found)] += 1
            candidate = connected and len(found) == 15
            sample = mi == oi % 6 and j == (41*oi) % len(pis)
            if sample or (candidate and not printed_candidate):
                E = core + fixed[mi] + [(snk[i],src[a]) for i,a in enumerate(p)]
                passed,W = direct(E,H,candidate)
                checked += 1
                assert connected == (passed == 172)
                if connected:
                    assert {H[h] for h in found} == set(H).intersection(W)
                if candidate and not printed_candidate:
                    assert len(W) == 63
                    print("CANDIDATE row orders (s,m,t), pi, middle arcs:",
                          order,p,matches[mi])
                    print("Passed original-vertex deletions:",passed)
                    print("Every arc (u,v): (deleted-vertex mask S, tail-shore mask X):",
                          sorted(W.items()), flush=True)
                    printed_candidate = True

assert tested == sum(hist.values()) == 101760
print("Labeled cases:", tested)
print("Not strongly 3-connected:", hist["not strongly 3-connected"])
print("Strongly 3-connected:", sum(hist[i] for i in range(16)))
print("Critical heavy arcs -> strongly 3-connected cases:",
      {i:hist[i] for i in range(16) if hist[i]})
for name,c in zip(("source -> sink", "other heavy row arc", "middle matching"), by_kind):
    print(name, "number critical -> cases:", dict(sorted(c.items())))
print("All 15 witnessed:", hist[15], "; independent original-vertex checks:", checked)
```
