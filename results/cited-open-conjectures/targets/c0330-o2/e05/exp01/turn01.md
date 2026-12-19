```python
from collections import Counter
from functools import cache
from itertools import combinations, combinations_with_replacement, permutations
from math import comb
import networkx as nx

def vertices(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit

def edge(A, i, j):
    A[i] |= 1 << j
    A[j] |= 1 << i

def witness(A, s, added=None):
    """Return (center, ordered ordinary P5), or None. A is never modified."""
    n = len(A)
    full = (1 << n) - 1
    pool = full
    if added is not None:
        i, j = added
        assert not (A[i] >> j) & 1
        # Called on H-free hosts: a new copy uses ij, so every center
        # other than i,j must already be a common neighbor of i,j.
        pool = (A[i] & A[j]) | (1 << i) | (1 << j)
        A = A.copy()
        edge(A, i, j)
    pool &= sum(1 << i for i in range(n) if A[i].bit_count() >= s + 4)

    def path(rest, p):
        if len(p) == 5:
            return p
        choices = rest if not p else rest & A[p[-1]]
        for x in vertices(choices):
            ans = path(rest ^ (1 << x), p + (x,))
            if ans is not None:
                return ans
        return None

    def centers(choices, common, left, c):
        if choices.bit_count() < left or common.bit_count() < left + 5:
            return None
        if not left:
            p = path(common, ())
            return None if p is None else (c, p)
        while choices.bit_count() >= left:
            bit = choices & -choices
            choices ^= bit
            i = bit.bit_length() - 1
            ans = centers(choices & A[i], common & A[i], left - 1, c + (i,))
            if ans is not None:
                return ans
        return None

    return centers(pool, full, s, ())

def check_witness(A, s, added, w):
    c, p = w
    assert len(c) == s and len(p) == 5 and len(set(c + p)) == s + 5
    required = {tuple(sorted(e)) for e in
                [*combinations(c, 2), *((i, j) for i in c for j in p),
                 *zip(p, p[1:])]}
    assert added in required
    assert all((i, j) == added or (A[i] >> j) & 1 for i, j in required)

def nonedges(A):
    return [(i, j) for i, j in combinations(range(len(A)), 2)
            if not (A[i] >> j) & 1]

# Positive control for the edge threshold and both sides of the containment test.
for s in (0, 4):
    A = [0] * (s + 10)
    for i, j in combinations(range(len(A)), 2):
        if i < s:
            edge(A, i, j)
    for i, j in [(0, 1), (2, 3), (2, 4), (2, 5),
                 (3, 6), (3, 7), (3, 8), (3, 9)]:
        edge(A, s + i, s + j)
    assert sum(r.bit_count() for r in A) // 2 == comb(s, 2) + 10*s + 8
    assert witness(A, s) is None and len(nonedges(A)) == 37
    for g in nonedges(A):
        check_witness(A, s, g, witness(A, s, g))
print("Controls: P5 and K4 join P5 hosts both free; 37/37 repairs each.", flush=True)

stats = {s: Counter() for s in range(4, 11)}
templates = []
for s, st in stats.items():
    d = s + 2
    for la in range(min(s, 7) + 1):
        for lb in range(la + 1):
            if la + lb < s:
                continue
            for ab in (0, 1):
                # C has labels 2,...,s+1. The initial la and final lb
                # vertices give every possible overlap whose union is C.
                J = ([(0, c) for c in range(2, 2 + la)] +
                     [(1, c) for c in range(d - lb, d)] +
                     ([(0, 1)] if ab else []))
                f = len(J)
                jd = tuple(sum(i in g for g in J) for i in range(d))
                if f < 3 or max(jd) > 7 or max(jd) == f:
                    continue
                assert min(jd) >= 1
                st["J"] += 1
                opts = {0}
                for i, j in combinations(range(d), 2):
                    if all(i in g or j in g for g in J):
                        opts.update((1 << i, 1 << j, (1 << i) | (1 << j)))
                for ms in combinations_with_replacement(sorted(opts), 7):
                    Q = 14 - sum(m.bit_count() for m in ms)
                    # e(G)-B = 3-f+Q+e(X).  Strict improvement means <=7.
                    cap = f + 4 - Q
                    if 2*cap < 14 - Q:
                        continue
                    if any(jd[i] + sum((m >> i) & 1 for m in ms) > 7
                           for i in range(d)):
                        continue
                    st["budget_cuts"] += 1
                    # For a J-edge at a vertex of J-degree h>=3, at most
                    # s+1-h common vertices are in D. Root v cannot fill
                    # the deficit alone or mix with X. Thus X needs K_(h-1).
                    h = max(jd)
                    if h >= 3 and comb(h - 1, 2) > cap:
                        continue
                    st["clique_budget_cuts"] += 1
                    counts = sorted(Counter(ms).items(), key=lambda t: (-t[1], t[0]))
                    miss = tuple(m for m, k in counts for _ in range(k))
                    shape = tuple(k for m, k in counts)
                    priority = tuple(sorted(J, key=lambda g: -max(jd[i] for i in g)))
                    templates.append((s, priority, miss, shape, cap))

capmax = max((t[-1] for t in templates), default=0)
print("s : J forms, cut multisets passing degree/budget, also passing clique budget")
for s, st in stats.items():
    print(s, st["J"], st["budget_cuts"], st["clique_budget_cuts"])
print("Maximum remaining e(X) budget:", capmax, flush=True)

# An atlas graph gives X without labels. Assign its vertices to the ordered
# cut-color classes, identifying assignments under its full automorphism group.
images = []
for p in permutations(range(7)):
    im = [0] * 128
    for m in range(1, 128):
        b = m & -m
        im[m] = im[m ^ b] | (1 << p[b.bit_length() - 1])
    images.append(bytes(im))

atlas = [H for H in nx.graph_atlas_g() if len(H) == 7]
assert len(atlas) == 1044
sparse = []
for H in atlas:
    if H.number_of_edges() > capmax:
        continue
    E = {(1 << i) | (1 << j) for i, j in H.edges()}
    aut = [im for im in images if all(im[g] in E for g in E)]
    rows = tuple(sum(1 << j for j in H[i]) for i in range(7))
    sparse.append((rows, len(E), aut))
print("Unlabeled X graphs within maximum budget:", len(sparse), flush=True)

@cache
def partitions(mask, sizes):
    if len(sizes) == 1:
        assert mask.bit_count() == sizes[0]
        return [(mask,)]
    result = []
    for part in combinations(vertices(mask), sizes[0]):
        b = sum(1 << i for i in part)
        result.extend((b,) + tail for tail in partitions(mask ^ b, sizes[1:]))
    return result

@cache
def colored_graphs(shape):
    parts = partitions(127, shape)
    result = []
    for rows, ne, aut in sparse:
        unseen = set(parts)
        for blocks in parts:
            if blocks not in unseen:
                continue
            unseen.difference_update(tuple(im[b] for b in blocks) for im in aut)
            order = tuple(i for b in blocks for i in vertices(b))
            xr = tuple(sum(1 << j for j, v in enumerate(order) if (rows[u] >> v) & 1)
                       for u in order)
            result.append((ne, tuple(r.bit_count() for r in xr), xr))
        assert not unseen
    return result

def search():
    for s, st in stats.items():
        d = s + 2
        v, x0, n = d, d + 1, s + 10
        B = comb(s, 2) + 10*s
        for ss, J, miss, shape, cap in templates:
            if ss != s:
                continue
            base = [0] * n
            for i, j in combinations(range(d), 2):
                if (i, j) not in J:
                    edge(base, i, j)
            for i in range(d):
                edge(base, i, v)
                for x, m in enumerate(miss):
                    if not (m >> i) & 1:
                        edge(base, i, x0 + x)
            need = tuple(m.bit_count() for m in miss)
            for ne, xd, xr in colored_graphs(shape):
                if ne > cap or any(a < b for a, b in zip(xd, need)):
                    continue
                A = base.copy()
                for x, r in enumerate(xr):
                    A[x0 + x] |= r << x0
                eG = sum(r.bit_count() for r in A) // 2
                assert eG == B + 3 - len(J) + 14 - sum(need) + ne <= B + 7
                assert min(r.bit_count() for r in A) == d
                st["hosts"] += 1
                if witness(A, s) is not None:
                    continue
                st["free"] += 1
                cert = {}
                groups = [("DD", J), ("vX", [(v, x0 + x) for x in range(7)])]
                first = set(J) | set(groups[1][1])
                groups.append(("rest", [g for g in nonedges(A) if g not in first]))
                for name, group in groups:
                    for g in group:
                        w = witness(A, s, g)
                        if w is None:
                            break
                        check_witness(A, s, g, w)
                        cert[g] = w
                    else:
                        st["pass_" + name] += 1
                        continue
                    break
                else:
                    assert set(cert) == set(nonedges(A))
                    print("COUNTEREXAMPLE:", dict(k=5, s=s, n=n, root=v,
                          edges=eG, conjectured=B+8,
                          adjacency=[list(vertices(r)) for r in A],
                          repairs=cert), flush=True)
                    return
        print("s =", s, {key: st[key] for key in
              ("hosts", "free", "pass_DD", "pass_vX", "pass_rest")}, flush=True)
    print("COMPLETE: zero saturated strict improvements in the rooted search.")

search()
```
