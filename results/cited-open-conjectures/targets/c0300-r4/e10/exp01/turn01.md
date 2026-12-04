```python
from collections import Counter
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, product
import networkx as nx

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length() - 1
        m ^= b

def graph(A):
    G = nx.empty_graph(len(A))
    G.add_edges_from((i, j) for i, row in enumerate(A) for j in bits(row) if i < j)
    return G

def alpha_oracle(A):
    @lru_cache(None)
    def f(m):
        if not m:
            return 0
        b = m & -m
        i = b.bit_length() - 1
        return max(f(m ^ b), 1 + f((m ^ b) & ~A[i]))
    return f

# Exact isomorphism key by equitable refinement and individualization.
def canonical(A):
    n = len(A)
    nbr = [tuple(bits(row)) for row in A]
    def search(c):
        while True:
            sig = [(c[i], tuple(sorted(c[j] for j in nbr[i]))) for i in range(n)]
            index = {x:k for k, x in enumerate(sorted(set(sig)))}
            nc = tuple(index[x] for x in sig)
            if len(set(c)) == len(index):
                c = nc
                break
            c = nc
        cells = {}
        for i, x in enumerate(c):
            cells.setdefault(x, []).append(i)
        if len(cells) == n:
            return tuple(sum(1 << c[j] for j in nbr[cells[k][0]]) for k in range(n))
        cell = min((z for z in cells.values() if len(z) > 1),
                   key=lambda z: (len(z), c[z[0]]))
        return min(search(c[:i] + (len(cells),) + c[i+1:]) for i in cell)
    return search(tuple(map(int.bit_count, A)))

small = {}
for G in nx.graph_atlas_g():
    n = len(G)
    if not n or not nx.is_connected(G) or max(dict(G.degree()).values()) > 3:
        continue
    if any(nx.triangles(G).values()) or not nx.check_planarity(G)[0]:
        continue
    A = tuple(sum(1 << j for j in G[i]) for i in range(n))
    a = alpha_oracle(A)((1 << n) - 1)
    small.setdefault((n, a), []).append(canonical(A))

def lower(n):
    return (3*n + 7)//8

# Unordered components of the residual after deleting a closed neighborhood.
# Every component must have a port to reconnect to one of the deleted leaves.
def residuals(n, a, k, lo=1):
    if n == 0:
        if a == 0:
            yield ()
        return
    if not k or a < lower(n):
        return
    for s in range(lo, n + 1):
        if 0 < n-s < s:
            continue
        for b in range(lower(s), min(s, a-lower(n-s)) + 1):
            components = connected(s, b, False)
            if not components:
                continue
            for tail in residuals(n-s, a-b, k-1, s):
                for H in components:
                    if tail and len(tail[0]) == s and H > tail[0]:
                        continue
                    yield (H,) + tail

def disjoint_union(parts):
    A, masks = [], []
    for H in parts:
        off = len(A)
        A.extend(row << off for row in H)
        masks.append(((1 << len(H)) - 1) << off)
    return tuple(A), masks

@lru_cache(None)
def connected(n, a, allow_cubic):
    if n <= 7:
        return tuple(A for A in small.get((n, a), ())
                     if allow_cubic or any(row.bit_count() < 3 for row in A))
    if not lower(n) <= a <= n:
        return ()
    out, rejected = set(), set()
    for d in range(1, 4 if allow_cubic else 3):
        # Choose a minimum-degree vertex; its d leaves are independent.
        r = n-d-1
        for b in range(max(lower(r), a-d), min(a-1, r) + 1):
            for parts in residuals(r, b, 2*d):
                R, cm = disjoint_union(parts)
                deg = [row.bit_count() for row in R]
                if sum(max(0, d-x) for x in deg) > 2*d:
                    continue
                full = (1 << r) - 1
                need = [sum(1 << i for i in range(r) if d-deg[i] >= j)
                        for j in (1, 2, 3)]
                cap = [sum(1 << i for i in range(r) if 3-deg[i] >= j)
                       for j in (1, 2, 3)]
                ports = list(bits(cap[0]))
                choices = []
                for size in range(d-1, 3):
                    for P in combinations(ports, size):
                        if size == 2 and R[P[0]] & (1 << P[1]):
                            continue
                        choices.append(sum(1 << i for i in P))
                f = alpha_oracle(R)
                for links in combinations_with_replacement(choices, d):
                    one = two = three = 0
                    for x in links:
                        three |= two & x
                        two |= one & x
                        one |= x
                    used = (one, two, three)
                    if any((z & ~c) or (h & ~z) for z, c, h in zip(used, cap, need)):
                        continue
                    if any(not (m & one) for m in cm):
                        continue
                    best = 1+b  # center selected
                    for size in range(1, d+1):
                        if b+size <= best:
                            continue
                        for J in combinations(links, size):
                            m = full
                            for x in J:
                                m &= ~x
                            best = max(best, size+f(m))
                            if best > a:
                                break
                        if best > a:
                            break
                    if best != a:
                        continue
                    A = list(R) + [0]*(d+1)
                    center = n-1
                    for j, x in enumerate(links, r):
                        A[j] = x | (1 << center)
                        A[center] |= 1 << j
                        for i in bits(x):
                            A[i] |= 1 << j
                    key = canonical(tuple(A))
                    if key not in out and key not in rejected:
                        (out if nx.check_planarity(graph(key))[0] else rejected).add(key)
    return tuple(sorted(out))

# In a 21-core, every vertex has degree >=2: a closed neighborhood
# of size <=2 would leave >=19 vertices and hence an independent 8-set.
# Thus every usable core vertex has capacity one.
@lru_cache(None)
def blockers(A):
    n = len(A)
    f = alpha_oracle(A)
    full = (1 << n) - 1
    a = f(full)
    P = [i for i in range(n) if A[i].bit_count() < 3]
    assert all(A[i].bit_count() == 2 for i in P)
    ans = []
    G = graph(A)
    for k in range(1, min(6, len(P))+1):
        for U in combinations(P, k):
            m = sum(1 << i for i in U)
            if any(z & m == z for z in ans) or f(full ^ m) == a:
                continue
            G.add_edges_from((n, i) for i in U)
            planar = nx.check_planarity(G)[0]
            G.remove_node(n)
            if planar:
                ans.append(m)
    return tuple(ans)

catalog = {}
for n, a in [(5, 2), (8, 3), (13, 5), (16, 6)]:
    catalog[n] = connected(n, a, True)
    profiles = Counter()
    for A in catalog[n]:
        B = blockers(A)
        profiles[(len(B), any(not (x & y) for x, y in combinations(B, 2)))] += 1
    print("component", n, "alpha", a, "classes", len(catalog[n]),
          "(number of minimal cofacial blockers, disjoint pair):", dict(profiles),
          flush=True)

# The complete disconnected order-21 list: total slack 1.
# A blocker of a product of maximum-set families contains a blocker
# in one component. Contracting a clean claw makes its ports cofacial.
for sizes in [(5,8,8), (5,16), (8,13)]:
    counts = Counter()
    for parts in product(*(catalog[n] for n in sizes)):
        if sizes == (5,8,8) and parts[1] > parts[2]:
            continue
        B, off = [], 0
        for A in parts:
            B.extend(m << off for m in blockers(A))
            off += len(A)
        counts["cores"] += 1
        counts["one_clean_claw_not_excluded"] += bool(B)
        counts["two_clean_claws_not_excluded"] += any(
            not (x & y) for x, y in combinations(B, 2))
    print("21-core partition", sizes, dict(counts), flush=True)
```
