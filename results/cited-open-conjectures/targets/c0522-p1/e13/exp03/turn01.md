```python
from itertools import permutations, combinations
from collections import Counter
import networkx as nx

D = range(6)
P = list(permutations(D))
identity = bytes(D)

# Enumerate reduced squares: first row and first column both 012345.
rows = [[] for _ in D]
for p in P:
    mask = sum(1 << (6*j + s) for j, s in enumerate(p))
    rows[p[0]].append((bytes(p), mask))

def reduced(r, used, square):
    if r == 6:
        yield square
        return
    for row, mask in rows[r]:
        if not (used & mask):
            yield from reduced(r + 1, used | mask, square + row)

def main_class(square):
    triples = [(i//6, i%6, s) for i, s in enumerate(square)]
    orbit = set()
    for a, b, c in permutations(range(3)):
        table = [bytearray(6) for _ in D]
        for v in triples:
            table[v[a]][v[b]] = v[c]
        for p in P:
            rr = [bytes(row[j] for j in p) for row in table]
            for first in rr:
                rename = bytes.maketrans(first, identity)
                orbit.add(b''.join(sorted(row.translate(rename) for row in rr)))
    return orbit

pending = set(reduced(1, sum(1 << (7*j) for j in D), identity))
assert len(pending) == 9408
classes = []
while pending:
    rep = min(pending)
    orbit = main_class(rep)
    assert orbit <= pending
    classes.append((rep, len(orbit)))
    pending -= orbit
assert len(classes) == 12

V = range(36)
B = [1 << i for i in V]
FULL = (1 << 36) - 1

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length() - 1
        m ^= b

def subsets(m):
    s = m
    while True:
        yield s
        if not s:
            break
        s = (s - 1) & m

def clique_number(m, H):
    if not m:
        return 0
    b = m & -m
    return max(clique_number(m ^ b, H),
               1 + clique_number(m & H[b.bit_length()-1], H))

def component(root, L, adj):
    seen = todo = B[root]
    while todo:
        b = todo & -todo
        new = adj[b.bit_length()-1] & L & ~seen
        todo = (todo ^ b) | new
        seen |= new
    return seen

def outside_matching(L, G):
    vertices = list(bits(FULL ^ L))
    graph = nx.Graph()
    graph.add_nodes_from(vertices)
    graph.add_edges_from((i, j) for i, j in combinations(vertices, 2)
                         if G[i] & B[j])
    m = nx.max_weight_matching(graph, maxcardinality=True)
    return sorted(tuple(sorted(e)) for e in m)[:9]

def test_root(x, y, deleted, H, G, tested, cores):
    adj = G.copy()
    if deleted:
        adj[x] ^= B[y]
        adj[y] ^= B[x]
    C = H[x] & H[y]
    X = H[x] & ~(C | B[y])
    Y = H[y] & ~(C | B[x])
    assert C.bit_count() == 6
    # Representatives of the t additional odd components form an H-clique in C.
    cap = clique_number(C, H)
    common = [[] for _ in range(7)]
    for c in subsets(C):
        common[c.bit_count()].append(c)

    # Every selected X vertex is in y's component, and conversely for Y.
    # Given selected X-subset a, m contains all allowable Y vertices.
    pairs = [(0, Y)]
    for i in bits(X):
        pairs += [(a | B[i], m & H[i]) for a, m in pairs]
    for a, m in pairs:
        size = 2 + a.bit_count()
        if size + m.bit_count() + 6 < 18 - cap:
            continue
        for b in subsets(m):
            base = B[x] | B[y] | a | b
            need = 18 - base.bit_count()
            for t in range(max(0, need - 6), min(cap, need) + 1):
                for c in common[need - t]:
                    L = base | c
                    tested[t] += 1
                    A = component(x, L, adj)
                    if A & B[y] or A.bit_count() % 2 == 0:
                        continue
                    rem = L ^ A
                    F = component(y, rem, adj)
                    if F.bit_count() % 2 == 0:
                        continue
                    rem ^= F
                    odd = 0
                    while rem and odd < t:
                        K = component((rem & -rem).bit_length()-1, rem, adj)
                        odd += K.bit_count() % 2
                        rem ^= K
                    if odd >= t:
                        cores[t] += 1
                        M = outside_matching(L, G)
                        if len(M) == 9:
                            return (x, y, t, list(bits(L)), M)
    return None

tested = [Counter(), Counter()]
cores = [Counter(), Counter()]
roots = [0, 0]
bad = [0, 0]
for number, (square, multiplicity) in enumerate(classes, 1):
    H = [sum(B[j] for j in V if i != j and
             (i//6 == j//6 or i%6 == j%6 or square[i] == square[j]))
         for i in V]
    G = [FULL ^ (B[i] | H[i]) for i in V]
    assert all(m.bit_count() == 20 for m in G)
    failures = [0, 0]
    for x, y in combinations(V, 2):
        # H-edge roots test G itself; G-edge roots test new deletion obstructions.
        d = int(bool(G[x] & B[y]))
        roots[d] += 1
        witness = test_root(x, y, d, H, G, tested[d], cores[d])
        if witness is not None:
            if not failures[d]:
                print("first witness:", number, ("G", "G-e")[d], witness)
            failures[d] += 1
            bad[d] += 1
    print("class", number, "reduced orbit", multiplicity,
          "square", '/'.join(''.join(map(str, square[i:i+6]))
                             for i in range(0, 36, 6)),
          "witnessed roots [original, deletion]", failures, flush=True)

for d, label in enumerate(("original", "deletion")):
    print(label, "roots", roots[d], "tested L by t", sorted(tested[d].items()),
          "Tutte cores by t", sorted(cores[d].items()), "witnessed roots", bad[d])
```
