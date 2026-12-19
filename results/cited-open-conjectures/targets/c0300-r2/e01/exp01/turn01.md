```python
from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import combinations, combinations_with_replacement
from math import lcm
import networkx as nx

def bits(s):
    while s:
        b = s & -s
        yield b.bit_length() - 1
        s ^= b

def edges(A):
    return [(u, v) for u, row in enumerate(A) for v in bits(row) if u < v]

def toggle(A, u, v):
    A[u] ^= 1 << v
    A[v] ^= 1 << u

def split(A, e, x):
    u, v = e
    toggle(A, u, v)
    toggle(A, u, x)
    toggle(A, x, v)

def pair_insert(A, e, f):
    n = len(A)
    B = list(A) + [0, 0]
    split(B, e, n)
    split(B, f, n + 1)
    toggle(B, n, n + 1)
    return tuple(B)

def signature(A):
    profiles = []
    for u in range(len(A)):
        front = seen = 1 << u
        profile = []
        while front:
            hood = internal = 0
            for v in bits(front):
                hood |= A[v]
                internal += (front & A[v]).bit_count()
            profile.append((front.bit_count(), internal))
            front = hood & ~seen
            seen |= front
        profiles.append(tuple(profile))
    return tuple(sorted(profiles))

class Registry:
    def __init__(self):
        self.buckets = defaultdict(list)

    def new(self, A):
        bucket = self.buckets[signature(A)]
        G = nx.Graph()
        G.add_nodes_from(range(len(A)))
        G.add_edges_from(edges(A))
        if any(nx.is_isomorphic(G, H) for H in bucket):
            return None
        bucket.append(G)
        return G

def triangles(A, E):
    idx = {e: 1 << j for j, e in enumerate(E)}
    return [idx[u, v] | idx[u, w] | idx[v, w]
            for u, v in E for w in bits(A[u] & A[v]) if v < w]

def children(n, levels):
    for A in levels[n - 2]:
        E = edges(A)
        tris = triangles(A, E)
        for i, j in combinations(range(len(E)), 2):
            if n == 16:
                if set(E[i]) & set(E[j]):
                    continue
                cut = (1 << i) | (1 << j)
                if any(not (t & cut) for t in tris):
                    continue
            yield pair_insert(A, E[i], E[j])
        if n == 16:
            continue
        for v in range(n - 2):
            a, b, c = bits(A[v])
            x, y = n - 2, n - 1
            B = list(A) + [0, 0]
            for i, j in [(v,b), (v,c), (x,b), (y,c), (v,x), (x,y), (y,v)]:
                toggle(B, i, j)
            yield tuple(B)
    if n == 16:
        # Every triangle-free cubic graph has a nonbridge edge. Deleting it
        # and smoothing its endpoints gives a connected simple planar parent.
        return
    if n - 4 in levels:
        for A in levels[n - 4]:
            x, y, z, t = range(n - 4, n)
            for u, v in edges(A):
                B = list(A) + [0]*4
                for i, j in [(u,v), (u,x), (v,t), (x,y), (x,z),
                             (y,z), (y,t), (z,t)]:
                    toggle(B, i, j)
                yield tuple(B)
    for k in levels:
        h = n - 2 - k
        if h < k or h not in levels:
            continue
        for ai, A in enumerate(levels[k]):
            for bi, B in enumerate(levels[h]):
                if k == h and bi < ai:
                    continue
                base = list(A) + [row << k for row in B] + [0, 0]
                for e in edges(A):
                    for u, v in edges(B):
                        C = base.copy()
                        split(C, e, n - 2)
                        split(C, (k + u, k + v), n - 1)
                        toggle(C, n - 2, n - 1)
                        yield tuple(C)

def independent(A, k):
    def visit(avail, need, chosen):
        if not need:
            yield chosen
            return
        while avail.bit_count() >= need:
            b = avail & -avail
            avail ^= b
            yield from visit(avail & ~A[b.bit_length()-1], need-1, chosen | b)
    return visit((1 << len(A)) - 1, k, 0)

def hull(S):
    # Phase I with Bland's rule, entirely over Q. Solve A*x = 3*1:
    # each column sums to six, hence any feasible x sums to eight.
    k = len(S)
    T = [[Q((s >> i) & 1) for s in S] +
         [Q(int(i == j)) for j in range(16)] + [Q(3)] for i in range(16)]
    basis = list(range(k, k + 16))
    red = [Q(6)]*k + [Q(0)]*16
    while True:
        j = next((j for j, r in enumerate(red) if r > 0), None)
        if j is None:
            break
        _, _, h = min((row[-1]/row[j], basis[i], i)
                      for i, row in enumerate(T) if row[j] > 0)
        pivot = T[h][j]
        p = [a/pivot for a in T[h]]
        for i, row in enumerate(T):
            f = row[j]
            if i != h and f:
                T[i] = [a - f*b for a, b in zip(row, p)]
        f = red[j]
        red = [a - f*b for a, b in zip(red, p)]
        T[h] = p
        basis[h] = j
    if not any(j >= k and T[i][-1] for i, j in enumerate(basis)):
        mix = [(S[j], T[i][-1]/8) for i, j in enumerate(basis)
               if j < k and T[i][-1]]
        assert all(p > 0 for s, p in mix) and sum(p for s, p in mix) == 1
        assert all(sum(p for s, p in mix if s & (1 << v)) == Q(3,8)
                   for v in range(16))
        return mix, None
    w = [1 + r for r in red[k:]]
    d = lcm(*(x.denominator for x in w))
    w = [int(x*d) for x in w]
    assert sum(w) > 0 and max(sum(w[i] for i in bits(s)) for s in S) <= 0
    shift = 1 + sum(map(abs, w))
    return None, [x + shift for x in w]

def search(n, cores):
    counts = Counter()
    types = Counter()
    reg = Registry()
    for A in cores:
        E = edges(A)
        tris = triangles(A, E)
        for seq in combinations_with_replacement(range(len(E)), 16 - n):
            counts["placements"] += 1
            cut = 0
            for j in seq:
                cut |= 1 << j
            if any(not (t & cut) for t in tris):
                continue
            counts["triangle_free"] += 1
            B = list(A) + [0]*(16-n)
            last = {}
            for x, j in enumerate(seq, n):
                u, v = E[j]
                split(B, (last.get(j, u), v), x)
                last[j] = x
            if next(independent(B, 7), None) is not None:
                continue
            counts["no_seven"] += 1
            G = reg.new(B)
            if G is None:
                continue
            assert nx.is_connected(G) and nx.check_planarity(G)[0]
            assert max(dict(G.degree()).values()) <= 3 and not any(nx.triangles(G).values())
            S = list(independent(B, 6))
            if not S:
                a = max(k for k in range(6) if next(independent(B, k), None) is not None)
                print("INDEPENDENCE COUNTEREXAMPLE", a, edges(B), flush=True)
                return False
            mix, w = hull(S)
            if w is not None:
                M = max(sum(w[v] for v in bits(s))
                        for k in range(7) for s in independent(B, k))
                assert min(w) >= 0 and 8*M < 3*sum(w)
                print("FRACTIONAL COUNTEREXAMPLE", "edges", edges(B), "weights", w,
                      "alpha", 6, "number_of_maximum_sets", len(S),
                      "M", M, "8M", 8*M, "3w(V)", 3*sum(w), flush=True)
                return False
            counts["certified_nonisomorphic"] += 1
            types[len(S)] += 1
            if counts["certified_nonisomorphic"] == 1:
                print("FIRST EXACT PASS", n, "edges", edges(B), "maximum_sets", len(S),
                      "distribution (hex mask, probability)",
                      [(f"{s:04x}", str(p)) for s,p in mix], flush=True)
    print("SEARCH", n, dict(counts), "histogram(number_of_max_sets:classes)",
          dict(sorted(types.items())), flush=True)
    return True

levels = {4: [tuple(15 ^ (1 << i) for i in range(4))]}
for n in (6, 8, 10, 12, 14, 16):
    reg = Registry()
    keep = []
    for A in children(n, levels):
        G = reg.new(A)
        if G is not None and nx.check_planarity(G)[0]:
            keep.append(A)
    levels[n] = keep
    print("CORE CENSUS", n, len(keep),
          "(triangle-free only)" if n == 16 else "(all)", flush=True)
    if n >= 12 and not search(n, keep):
        break
else:
    print("DONE: every tight isomorphism class in the specified search passed exactly.")
```
