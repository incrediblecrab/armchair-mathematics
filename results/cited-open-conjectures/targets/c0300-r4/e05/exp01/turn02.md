```python
import itertools as it
import shutil
from collections import Counter, defaultdict
from functools import lru_cache
import networkx as nx

print("Generators:", {x: shutil.which(x) for x in ("plantri", "geng", "nauty-geng")}, flush=True)

def code(G):
    return nx.to_graph6_bytes(G, header=False).decode().strip()

def read(s):
    return nx.from_graph6_bytes(s.encode())

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length() - 1
        m ^= b

def alpha_function(G):
    a = [sum(1 << v for v in G[u]) for u in range(len(G))]
    @lru_cache(None)
    def alpha(m):
        if not m:
            return 0
        u = min(bits(m), key=lambda v: (a[v] & m).bit_count())
        rest = m ^ (1 << u)
        take = 1 + alpha(rest & ~a[u])
        return take if (m & a[u]).bit_count() < 2 else max(take, alpha(rest))
    return alpha, a

class Catalogue:
    def __init__(self):
        self.graphs = []
        self.buckets = defaultdict(list)

    def add(self, G):
        key = (G.number_of_edges(), tuple(sorted(
            tuple(sorted(Counter(d.values()).items()))
            for _, d in nx.all_pairs_shortest_path_length(G))))
        if any(nx.is_isomorphic(G, H) for H in self.buckets[key]):
            return
        assert nx.is_connected(G) and nx.check_planarity(G)[0]
        assert max(dict(G.degree()).values()) <= 3 and not any(nx.triangles(G).values())
        alpha, _ = alpha_function(G)
        assert 8 * alpha((1 << len(G))-1) == 3 * len(G)
        self.buckets[key].append(G)
        self.graphs.append(G)
        print("CORE", len(G), len(self.graphs), "ports", sum(d == 2 for _, d in G.degree()),
              "bridges", len(list(nx.bridges(G))), code(G), flush=True)

def hamiltonian16(cat):
    n = 16
    C = nx.cycle_graph(n)
    chords = [(u, v) for u, v in it.combinations(range(n), 2) if 3 <= v-u <= n-3]
    cm = [(1 << u) | (1 << v) for u, v in chords]
    compatible = [sum(1 << j for j, b in enumerate(cm) if not a & b) for a in cm]
    targets = [sum(1 << v for v in s) for s in it.combinations(range(n), 7)
               if all((s[(i+1) % 7]-s[i]) % n >= 2 for i in range(7))]
    options = [sum(1 << j for j, a in enumerate(cm) if a & t == a) for t in targets]
    hits = [sum(1 << i for i, t in enumerate(targets) if a & t == a) for a in cm]
    seen = set()
    def leaf(chosen):
        ed = [chords[j] for j in bits(chosen)]
        orbit_key = min(tuple(sorted(tuple(sorted(((r+s*u) % n, (r+s*v) % n)))
                                     for u, v in ed))
                        for r in range(n) for s in (-1, 1))
        if orbit_key not in seen:
            seen.add(orbit_key)
            H = C.copy()
            H.add_edges_from(ed)
            if nx.check_planarity(H)[0]:
                cat.add(H)
    def search(chosen, avail, unmet):
        if unmet:
            branch = min((avail & options[i] for i in bits(unmet)), key=int.bit_count)
        else:
            leaf(chosen)
            branch = avail
        while branch:
            b = branch & -branch
            j = b.bit_length()-1
            branch ^= b
            avail ^= b
            search(chosen | b, avail & compatible[j], unmet & ~hits[j])
    search(0, (1 << len(cm))-1, (1 << len(targets))-1)

def shores(H):
    n = len(H)
    full = (1 << n)-1
    ports = [u for u, d in H.degree() if d == 2]
    choices = ([(None, (u,)) for u in ports] +
               [(None, p) for p in it.combinations(ports, 2)] +
               [(p, p) for p in H.edges()])
    for rem, p in choices:
        G = H.copy()
        if rem is not None:
            G.remove_edge(*rem)
        alpha, a = alpha_function(G)
        free = full ^ sum(1 << u for u in p)
        prof = []
        for m in range(1 << len(p)):
            chosen = [p[j] for j in bits(m)]
            if any(G.has_edge(u, v) for u, v in it.combinations(chosen, 2)):
                prof.append(-100)
            else:
                rest = free
                for u in chosen:
                    rest &= ~a[u]
                prof.append(len(chosen) + alpha(rest))
        yield G, p, prof

def join(A, B, cat):
    for (H, p, h), (K, q, k) in it.product(shores(A), shores(B)):
        if len(p) != len(q):
            continue
        for perm in it.permutations(range(len(q))):
            def translate(m):
                return sum(1 << perm[j] for j in bits(m))
            if max(h[i]+k[j] for i in range(len(h)) for j in range(len(k))
                   if not translate(i) & j) != 3*(len(H)+len(K))//8:
                continue
            G = nx.disjoint_union(H, K)
            G.add_edges_from((u, len(H)+q[perm[i]]) for i, u in enumerate(p))
            if nx.is_connected(G) and nx.check_planarity(G)[0]:
                cat.add(G)

B = nx.cycle_graph(8)
B.add_edges_from([(0, 4), (1, 5)])
c16 = Catalogue()
join(B, B, c16)
hamiltonian16(c16)
c24 = Catalogue()
for s in (
    "Whe?GT?@H??DC??A_G??D?_???g?_O?G???B??OO??__??d",
    "WhdGKC??H?_@?H?C_?G@@?????G_?G??C??H??@G???_?@@",
    "WhdGKC??H?_@?H?C_?G@@?????GC?G??C??H??@G???_?@@",
    "WhdGKC??H?a@?H?C_?G@@?????GC?G??C??H??@G???_?@@",
    "WhdGKC??H?_@?H?C_?G@@?????G_?G?GC??H??@G???_?@@",
    "WhdGKC??H?a@?H?C_?G@@?????GC?GA?C??H??@G???_?@@",
):
    c24.add(read(s))
for H in c16.graphs:
    join(H, B, c24)
print("Recovered:", len(c16.graphs), "/ 6;", len(c24.graphs), "/ 16", flush=True)
```
