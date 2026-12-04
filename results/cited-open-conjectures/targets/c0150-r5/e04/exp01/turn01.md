```python
from collections import Counter
from functools import cache, lru_cache
from itertools import product
from math import prod
import networkx as nx

P = 998244353
points = (3, 9)
inv = {q: [0] + [pow((1 - pow(q, j, P)) % P, -1, P) for j in range(1, 25)]
       for q in points}

def rooted(B, v, parent):
    return tuple(sorted(rooted(B, u, v) for u in B[v] if u != parent))

@cache
def splits(d, anchored):
    return [(tuple(i for i in range(d) if not (s >> i) & 1),
             tuple(i for i in range(d) if (s >> i) & 1))
            for s in range(0, 1 << d, 2 if anchored else 1)]

def endpoint_children(Q, anchored):
    for choices in product(*(planted(child) for child in Q)):
        trees = [t for t, _ in choices]
        weight = prod(w for _, w in choices)
        for left, right in splits(len(Q), anchored):
            yield (tuple(sorted(trees[i] for i in left)),
                   tuple(sorted(trees[i] for i in right)), weight)

@lru_cache(maxsize=1024)
def planted(Q):
    # The incoming quotient edge meets the first endpoint of this pair.
    counts = Counter()
    for near, far, w in endpoint_children(Q, False):
        counts[tuple(sorted(near + (far,)))] += w
    return tuple(counts.items())

def free_codes(B):
    # Unique matching => the quotient center determines an invariant edge:
    # its pair edge for one center, or its connecting edge for two centers.
    # Cutting this edge gives an unordered pair of ordinary rooted tree codes.
    centers = nx.center(B)
    counts = Counter()
    if len(centers) == 1:
        Q = rooted(B, centers[0], None)
        for a, b, w in endpoint_children(Q, True):
            counts[tuple(sorted((a, b)))] += w
    else:
        u, v = centers
        for a, wa in planted(rooted(B, u, v)):
            for b, wb in planted(rooted(B, v, u)):
                counts[tuple(sorted((a, b)))] += wa * wb
    return counts

@lru_cache(maxsize=8192)
def message(t, q):
    # h[i] is [z^(i+1)] F_t(z), where F_t(z)=z*prod(S_child-F_child(z)).
    h = [1]
    for child in t:
        g, s = message(child, q)
        tmp = [0] * (len(h) + len(g))
        for i, x in enumerate(h):
            tmp[i] += x * s
            for j, y in enumerate(g, i + 1):
                tmp[j] -= x * y
        h = [x % P for x in tmp]
    return h, sum(x * inv[q][i] for i, x in enumerate(h, 1)) % P

@lru_cache(maxsize=4096)
def moments(t, q):
    f, _ = message(t, q)
    return [sum(x * inv[q][i+j] for i, x in enumerate(f, 1)) % P
            for j in range(25 - len(f))]

def residue(code, q):
    a, b = code
    ma = moments(a, q)
    fb, sb = message(b, q)
    assert len(ma) > len(fb)
    # Subtract the assignments in which the two roots have the same color.
    return (ma[0] * sb - sum(ma[j] * x for j, x in enumerate(fb, 1))) % P

for q in points:
    p1, p2, p3, p4 = inv[q][1:5]
    assert residue((((),), ((),)), q) == (
        p1**4 - 3*p1**2*p2 + 2*p1*p3 + p2**2 - p4) % P

def edges(code):
    es = []
    labels = iter(range(24))
    def visit(t):
        v = next(labels)
        for child in t:
            es.append((v, visit(child)))
        return v
    u, v = map(visit, code)
    return sorted(es + [(u, v)])

def normalized_polynomial(code, n):
    # Through degree K only colors 0..K occur. Pack the coefficients with
    # enough bits that even all (K+1)^n unrestricted colorings cannot carry.
    K = n*(n-1)//2
    bits = ((K+1)**n).bit_length()
    mask = (1 << (bits*(K+1))) - 1
    @cache
    def conditional(t):
        children = [conditional(c) for c in t]
        row = []
        for color in range(K+1):
            v = 1 << (bits*color)
            for total, childrow in children:
                v = (v * (total - childrow[color])) & mask
            row.append(v)
        return sum(row) & mask, row
    a, b = code
    packed, _ = conditional(tuple(sorted(a + (b,))))
    digit = (1 << bits) - 1
    h = [(packed >> (bits*i)) & digit for i in range(K+1)]
    for j in range(1, n+1):
        for i in range(K, j-1, -1):
            h[i] -= h[i-j]
    return h

for m, expected in ((11, 235), (12, 551)):
    stats = Counter()
    for B in nx.nonisomorphic_trees(m):
        codes = free_codes(B)
        k = len(codes)
        raw = sum(codes.values())
        assert raw == 1 << (m-2)
        maxdeg = max(d for _, d in B.degree())
        if maxdeg == 2:
            assert k == ((1 << (m-2)) + (1 << ((m-1)//2))) // 2
            print("path quotient:", m, "codes:", k, flush=True)
        if maxdeg == m-1:
            assert k == (m-1)//2 + 1

        groups = {}
        for code in codes:
            r = tuple(residue(code, q) for q in points)
            if r in groups:
                for other in groups[r]:
                    f = normalized_polynomial(other, 2*m)
                    g = normalized_polynomial(code, 2*m)
                    if f == g:
                        print("CERTIFIED", "edges:", edges(other), edges(code),
                              "codes:", other, code, "D_n S, ascending:", f, flush=True)
                    else:
                        j = next(i for i in range(len(f)) if f[i] != g[i])
                        print("modular tie only:", r, "first differing weight:",
                              j, f[j], g[j], flush=True)
            groups.setdefault(r, []).append(code)

        stats.update(quotients=1, assignments=raw, canonical_codes=k,
                     within_quotient_pairs=k*(k-1)//2,
                     distinct_at_3=len({r[0] for r in groups}),
                     distinct_at_9=len({r[1] for r in groups}),
                     distinct_residue_pairs=len(groups),
                     quotients_with_deficit=int(k != len(groups)),
                     tied_tree_pairs=sum(len(v)*(len(v)-1)//2 for v in groups.values()))
    assert stats["quotients"] == expected
    print("order", 2*m, "(distinct counts summed within quotients):", dict(stats), flush=True)
```
