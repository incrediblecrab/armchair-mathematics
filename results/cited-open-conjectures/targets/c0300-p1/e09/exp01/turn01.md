```python
from collections import Counter, defaultdict
from itertools import combinations, permutations
from shutil import which
from subprocess import run
import networkx as nx
from pysat.solvers import Solver

counts = dict(zip(range(26, 41, 2), (1, 2, 3, 6, 6, 15, 17, 40)))

def parse_planar_code(data):
    header = b">>planar_code<<"
    if data.startswith(header):
        data = data[len(header):]
    i = 0
    while i < len(data):
        n = data[i]
        i += 1
        assert 0 < n < 128
        g = nx.Graph()
        g.add_nodes_from(range(n))
        for u in range(n):
            while data[i]:
                g.add_edge(u, data[i] - 1)
                i += 1
            i += 1
        yield g

def poly_faces(g):
    ok, emb = nx.check_planarity(g)
    assert ok
    seen = set()
    return [tuple(emb.traverse_face(u, v, seen))
            for u in emb for v in emb[u] if (u, v) not in seen]

def dualize(faces):
    g = nx.Graph()
    g.add_nodes_from(range(len(faces)))
    sides = defaultdict(list)
    for i, f in enumerate(faces):
        for u, v in zip(f, f[1:] + f[:1]):
            sides[tuple(sorted((u, v)))].append(i)
    for a, b in sides.values():
        g.add_edge(a, b)
    return g

def from_buckygen(exe):
    result = []
    for n, expected in counts.items():
        cmd = run([exe, str(n // 2 + 2)], capture_output=True, timeout=20)
        if cmd.returncode or not cmd.stdout.startswith(b">>planar_code<<"):
            return None
        gs = list(parse_planar_code(cmd.stdout))
        if len(gs) != expected:
            return None
        for g in gs:
            if len(g) == n // 2 + 2:
                g = dualize(poly_faces(g))
            assert len(g) == n
            result.append(("buckygen", g))
    return result

# Offline fallback: grow a disk of dual triangles. The next vertex is
# attached across the last-first boundary edge. Each boundary vertex
# with one unfilled neighbor there forces another triangle in the fan.
def arc(d):
    l, r = 0, len(d) - 1
    while l <= r and d[l] == 1:
        l += 1
    while r >= l and d[r] == 1:
        r -= 1
    return l, r

def next_deficits(d, l, r, k):
    s = list(d[l:r+1])
    s[0] -= 1
    s[-1] -= 1
    return tuple(s) + (k - (len(d) - r + l + 1),)

def words():
    def visit(word, d, p, h):
        l, r = arc(d)
        if l > r:
            k = len(d)
            if k in (5, 6) and p + (k == 5) == 12 and h + (k == 6) <= 10:
                if 2 * (len(word) - 1) in counts:
                    yield word + (k,)
            return
        if l == r or len(word) >= 21:
            return
        touched = len(d) - r + l + 1
        for k in (5, 6):
            if k > touched and p + (k == 5) <= 12 and h + (k == 6) <= 10:
                yield from visit(word + (k,), next_deficits(d, l, r, k),
                                 p + (k == 5), h + (k == 6))
    for a in (5, 6):
        for b in (5, 6):
            for c in (5, 6):
                w = (a, b, c)
                yield from visit(w, tuple(k-2 for k in w), w.count(5), w.count(6))

def decode(word):
    b = [0, 1, 2]
    d = tuple(k-2 for k in word[:3])
    faces = [(0, 1, 2)]
    for v, k in enumerate(word[3:], 3):
        l, r = arc(d)
        if l > r:
            assert v == len(word)-1 and len(b) == k
            walk = b + b[:1]
        else:
            assert l < r
            walk = b[r:] + b[:l+1]
            b = b[l:r+1] + [v]
            d = next_deficits(d, l, r, k)
        faces.extend((x, y, v) for x, y in zip(walk, walk[1:]))
    return faces

def equivalent_words(word, faces):
    opposite = defaultdict(list)
    adj = [set() for _ in word]
    for f in faces:
        for i in range(3):
            u, v, x = f[i], f[(i+1)%3], f[(i+2)%3]
            opposite[tuple(sorted((u, v)))].append(x)
            adj[u].add(v)
            adj[v].add(u)
    assert tuple(map(len, adj)) == word
    for f in faces:
        for start in permutations(f):
            b = list(start)
            used = set(b)
            seq = [word[v] for v in b]
            d = tuple(k-2 for k in seq)
            while len(seq) < len(word):
                out = [x for x in opposite[tuple(sorted((b[-1], b[0])))] if x not in used]
                if len(out) != 1:
                    break
                x, = out
                k = word[x]
                l, r = arc(d)
                if l > r:
                    if len(seq)+1 == len(word) and set(b) == adj[x]:
                        yield tuple(seq + [k])
                    break
                touched = b[r:] + b[:l+1]
                if l == r or k <= len(touched) or set(touched) != adj[x] & used:
                    break
                b = b[l:r+1] + [x]
                d = next_deficits(d, l, r, k)
                seq.append(k)
                used.add(x)

def from_spirals():
    known = set()
    result = []
    for w in words():
        if w in known:
            continue
        f = decode(w)
        known.update(equivalent_words(w, f))
        assert w in known
        result.append(("".join(map(str, w)), dualize(f)))
    return result

exe = which("buckygen")
graphs = from_buckygen(exe) if exe else None
if graphs is None:
    graphs = from_spirals()
print("generator:", "buckygen" if graphs[0][0] == "buckygen" else "dual face spirals")
print("orders:", sorted(Counter(len(g) for _, g in graphs).items()), flush=True)

buckets = defaultdict(list)
results = Counter()
for label, g in graphs:
    n = len(g)
    assert nx.is_connected(g) and set(dict(g.degree()).values()) == {3}
    assert not any(nx.triangles(g).values())
    faces = poly_faces(g)
    assert Counter(map(len, faces)) == {5: 12, 6: n//2-10}
    pent = sorted(tuple(sorted(f)) for f in faces if len(f) == 5)
    # An exact nonisomorphism check, bucketed by an invariant of the dual.
    h = dualize(faces)
    sig = tuple(sorted(tuple(sorted((dist, h.degree[v]) for v, dist in
                       nx.single_source_shortest_path_length(h, u).items())) for u in h))
    assert not any(nx.is_isomorphic(h, old) for old in buckets[sig])
    buckets[sig].append(h)

    clauses = [[-u-1, -v-1] for u, v in g.edges()]
    clauses.extend([v+1 for v in four] for f in pent for four in combinations(f, 4))
    with Solver(bootstrap_with=clauses) as sat:
        full = sat.solve()
        if full:
            I = {x-1 for x in sat.get_model() if x > 0}
            assert all(not ({u, v} <= I) for u, v in g.edges())
            assert all(len(I.intersection(f)) == 2 for f in pent)
            A = 24
        else:
            H = g.subgraph(set().union(*map(set, pent)))
            I = max(nx.find_cliques(nx.complement(H)),
                    key=lambda s: sum(len(set(s).intersection(f)) for f in pent))
            A = sum(len(set(I).intersection(f)) for f in pent)
    results[n, A] += 1
    if not full or results[n, A] == 1:
        print("case", n, label, "A", A, "D", 180-8*A,
              "graph6", repr(nx.to_graph6_bytes(g, header=False).strip().decode()),
              "I", sorted(I), flush=True)
print("histogram (order,A):", sorted(results.items()))
print("coverage matches fullerene census:", Counter(len(g) for _, g in graphs) == counts)
```
