```python
from itertools import combinations
from math import comb
import networkx as nx

def product_bound(p, q, s):
    def factor(t, extra):
        r, e = divmod(extra, 2)
        return (1 << e) * sum(comb(t + 2*r, j) for j in range(r + 1))
    return max(factor(p, a) * factor(q, s-a) for a in range(s + 1))

def experiment(s):
    h = s // 2
    prefixes = [(1 << j) - 1 for j in range(s + 1)]
    # Type (u, W, c): u omissions in [p], middle s-bit mask W,
    # c present in the last q coordinates. Rank is p + i.
    def offset(T):
        u, W, c = T
        return W.bit_count() + c - u

    def compatible(A, B):
        u, W, _ = A
        v, Z, _ = B
        need = u + v + max(0, offset(A) + offset(B) - s)
        # A successful prefix must have p <= t <= n-q: d_t <= t
        # and d_t <= |A|+|B|-t. Thus only t=p+j needs examination.
        return any((W & mask).bit_count() + (Z & mask).bit_count() - j >= need
                   for j, mask in enumerate(prefixes))

    G = nx.Graph()
    # Self-compatibility requires distance to some prefix <= min(i,s-i).
    # At t=p+j that distance is at least u+c, hence u+c <= h.
    coords = [(d-c, c) for d in range(h+1) for c in range(d+1)]
    for u, c in coords:
        for W in range(1 << s):
            T = (u, W, c)
            if 0 <= offset(T) <= s and compatible(T, T):
                G.add_node(T)
    G.add_edges_from((A, B) for A, B in combinations(list(G), 2)
                     if compatible(A, B))

    # Independent check on physical sets, without using the prefix-minimum
    # intersection formula: compare every pair of actual left-shift ideals.
    p = q = 2
    n = p + q + s
    raw = [x for x in range(1 << n) if p <= x.bit_count() <= p+s]
    positions = {x: tuple(i for i in range(n) if x >> i & 1) for x in raw}
    ideal, forbidden, idealbits = {}, {}, {}
    for x in raw:
        ideal[x] = [z for z in raw if len(positions[z]) == len(positions[x])
                    and all(a <= b for a, b in zip(positions[z], positions[x]))]
        idealbits[x] = sum(1 << z for z in ideal[x])
        forbidden[x] = sum(1 << y for y in raw if
                           (x & y).bit_count() < p or (x | y).bit_count() > n-q)
    blocked = {}
    for x in raw:
        b = 0
        for z in ideal[x]:
            b |= forbidden[z]
        blocked[x] = b
    def label(x):
        return (p - (x & ((1 << p)-1)).bit_count(),
                (x >> p) & ((1 << s)-1), (x >> (p+s)).bit_count())
    good = [x for x in raw if not (blocked[x] & idealbits[x])]
    assert all((label(x) in G) == (not (blocked[x] & idealbits[x])) for x in raw)
    for x, y in combinations(good, 2):
        A, B = label(x), label(y)
        assert (A == B or G.has_edge(A, B)) == (not (blocked[x] & idealbits[y]))

    # Members of a type are mutually compatible and have identical external
    # conflicts. Thus positive-weight maximization may take whole types
    # without imposing an extra symmetry assumption on the original search.
    index = {uc: j for j, uc in enumerate(coords)}
    representatives = {}
    count = 0
    for clique in nx.find_cliques(G):
        count += 1
        a = [0] * len(coords)
        for u, W, c in clique:
            a[index[u, c]] += 1
        representatives.setdefault(tuple(a), clique)
    front = []
    for a in sorted(representatives, reverse=True):
        if not any(all(bj >= aj for bj, aj in zip(b, a)) for b in front):
            front.append(a)
    print("slack", s, "types", len(G), "compatible edges", G.number_of_edges(),
          "physical survivors at p=q=2", len(good), "maximal cliques", count,
          "distinct count vectors", len(representatives), "Pareto vectors", len(front))
    print("coordinates", coords, "frontier", front, flush=True)

    def verify_win(p, q, clique, score, M):
        n = p + q + s
        full = (1 << p) - 1
        family = set()
        for u, W, c in clique:
            for U in combinations(range(p), u):
                base = (full ^ sum(1 << j for j in U)) | (W << p)
                for C in combinations(range(p+s, n), c):
                    family.add(base | sum(1 << j for j in C))
        F = sorted(family)
        assert len(F) == score > M
        mi, mo = n, n
        for j, x in enumerate(F):
            for y in F[:j+1]:
                mi = min(mi, (x & y).bit_count())
                mo = min(mo, n - (x | y).bit_count())
        assert mi >= p and mo >= q
        print("WIN n,p,q,size,M,min_intersection,min_common_omission",
              n, p, q, len(F), M, mi, mo, "types", sorted(clique), flush=True)

    pairs = ([(m, m) for m in range(2, 65)] if s == 3 else
             [(p, q) for q in range(2, 65) for p in range(2, q+1)])
    samples = []
    for p, q in pairs:
        weights = [comb(p, u) * comb(q, c) for u, c in coords]
        score, a = max((sum(x*y for x, y in zip(v, weights)), v) for v in front)
        M = product_bound(p, q, s)
        assert score >= M
        if score > M:
            verify_win(p, q, representatives[a], score, M)
            return True
        if (p, q) in {(2,2), (2,4), (6,8), (16,16), (2,64), (64,64)}:
            samples.append((p, q, score))
    print("M+1 infeasible in", len(pairs), "instances; (p,q,optimum)", samples,
          flush=True)
    return False

for slack in (3, 4, 5):
    if experiment(slack):
        break
```
