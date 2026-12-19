```python
from itertools import combinations, permutations, product
from functools import cache
from collections import Counter
import networkx as nx

# Petersen = KG(5,2). Vertex and edge indices are lexicographic, starting at 0.
V = list(combinations(range(5), 2))
E = [(i, j) for i, j in combinations(range(10), 2) if set(V[i]).isdisjoint(V[j])]
assert len(E) == 15
stab = []
for pi in permutations(range(5)):
    f = [V.index(tuple(sorted(pi[x] for x in v))) for v in V]
    g = tuple(E.index(tuple(sorted((f[i], f[j])))) for i, j in E)
    if g[0] == 0:
        stab.append(g)
assert len(stab) == 8

def bits(s):
    while s:
        b = s & -s
        yield b.bit_length() - 1
        s ^= b

def enc(k, a, b):
    return 12*k + 4*a + b

def dec(p):
    return p//12, (p//4)%3, p%4

def compatible(p, q):
    k, a, b = dec(p)
    l, x, y = dec(q)
    return k != l and a+x+1 > 2 and b+y+1 > 3

compat = [sum(1 << q for q in range(48) if compatible(p, q)) for p in range(48)]
stronger = []
for p in range(48):
    k, a, b = dec(p)
    stronger.append(sum(1 << enc(k, x, y) for x in range(a, 3) for y in range(b, 4)
                        if (x, y) != (a, b)))

@cache
def maximal(s):
    return sum(1 << p for p in bits(s) if not (s & stronger[p]))

@cache
def accepts(s):
    out = 0
    for p in bits(s):
        out |= compat[p]
    return out

def down(s):
    return sum(1 << p for p in range(48) if s & (stronger[p] | (1 << p)))

def show(s):
    return ['ABCD'[k] + str(a) + str(b) for k, a, b in map(dec, bits(s))]

def enumerate_block(cuts):
    G = nx.Graph()
    G.add_nodes_from(range(10 + len(cuts)))
    ports = list(range(10, len(G)))
    for e, (u, v) in enumerate(E):
        if e in cuts:
            w = 10 + cuts.index(e)
            G.add_edges_from(((u, w), (w, v)))
        else:
            G.add_edge(u, v)
    d = dict(nx.all_pairs_shortest_path_length(G))
    assert all(d[u][v] >= 2 for u, v in combinations(ports, 2))
    ball = [[sum(1 << u for u in G if d[v][u] <= r) for v in G] for r in range(4)]
    order = []
    left = set(G)
    while left:
        v = max(left, key=lambda x: (sum(d[x][u] == 1 for u in order),
                                     sum(d[x][u] <= 2 for u in order), G.degree(x), -x))
        order.append(v)
        left.remove(v)
    masks = [0]*4
    colour = [-1]*len(G)
    rows = set()
    count = 0

    def visit(i):
        nonlocal count
        if i == len(G):
            row = []
            for v in ports:
                k = colour[v]
                a = 0 if k == 2 else 1 if ball[1][v] & masks[2] else 2
                b = (0 if k == 3 else 1 if ball[1][v] & masks[3] else
                     2 if ball[2][v] & masks[3] else 3)
                row.append(enc(k, a, b))
            rows.add(tuple(row))
            count += 1
            return
        v = order[i]
        bit = 1 << v
        for k, r in enumerate((1, 1, 2, 3)):
            if not (masks[k] & ball[r][v]):
                masks[k] |= bit
                colour[v] = k
                visit(i+1)
                masks[k] ^= bit

    visit(0)
    return sorted(rows), count

assert enumerate_block(())[1] == 0
tables = {}
for k in range(3):
    stats = []
    for t in permutations(range(1, 15), k):
        orbit = {tuple(g[e] for e in t) for g in stab}
        if t != min(orbit):
            continue
        rows, ncol = enumerate_block((0,) + t)
        cols = [{} for _ in range(k+1)]
        for i, row in enumerate(rows):
            for j, p in enumerate(row):
                cols[j][p] = cols[j].get(p, 0) | (1 << i)
        tables[t] = ((1 << len(rows))-1, cols)
        stats.append((len(orbit), ncol, len(rows)))
    print("children, orbit reps, labelled placements, colouring range, joint-profile range:",
          k, len(stats), sum(w for w,n,r in stats),
          (min(n for w,n,r in stats), max(n for w,n,r in stats)),
          (min(r for w,n,r in stats), max(r for w,n,r in stats)), flush=True)

@cache
def allowed_rows(t, j, child):
    compatible_profiles = accepts(child)
    out = 0
    for p, rows in tables[t][1][j].items():
        if compatible_profiles & (1 << p):
            out |= rows
    return out

def transfer(t, children):
    live, cols = tables[t]
    for j, child in enumerate(children, 1):
        live &= allowed_rows(t, j, child)
    return maximal(sum(1 << p for p, rows in cols[0].items() if rows & live))

states, recipes, sizes, index = [], [], [], {}
def register(t, ch):
    s = transfer(t, tuple(states[i] for i in ch))
    if s in index:
        return
    i = len(states)
    index[s] = i
    states.append(s)
    recipes.append((t, ch))
    sizes.append(11 + len(t) + sum(sizes[j] for j in ch))
    for j in range(i+1):
        if not (accepts(s) & states[j]):
            print("INCOMPATIBLE: join free ports of recipes", i, j,
                  "vertices", sizes[i]+sizes[j])
            needed = set()
            def collect(h):
                if h not in needed:
                    needed.add(h)
                    for u in recipes[h][1]:
                        collect(u)
            collect(i)
            collect(j)
            print("Edge numbering:", E)
            for h in sorted(needed):
                print("id, child edges, child recipe IDs, maximal profiles:",
                      h, *recipes[h], show(states[h]))
            raise SystemExit

register((), ())
old = 0
roundno = 0
while old < len(states):
    n = len(states)
    roundno += 1
    for t in tables:
        if t:
            for ch in product(range(n), repeat=len(t)):
                if max(ch) >= old:
                    register(t, ch)
    print("round, input states, newly reached:", roundno, n, len(states)-n, flush=True)
    old = n

N = len(states)
print("CLOSED: states, unordered pairs including equal, incompatible:",
      N, N*(N+1)//2, 0)
print("Maximal-profile count histogram:", sorted(Counter(s.bit_count() for s in states).items()))
common = (1 << 48)-1
for s in states:
    common &= down(s)
common = maximal(common)
print("Common guaranteed lower bounds:", show(common))
print("Compatible common bounds:",
      next(((show(1<<p)[0], show(1<<q)[0]) for p in bits(common) for q in bits(common)
            if compatible(p,q)), None))
print("Common bounds alone inductive:",
      all(down(transfer(t, (common,)*len(t))) & common == common for t in tables))
minimal = [s for s in states if not any(t != s and down(t) & down(s) == down(t)
                                         for t in states)]
print("Inclusion-minimal guaranteed sets:", [show(s) for s in minimal])
if N <= 20:
    for i, s in enumerate(states):
        print("state", i, show(s), "first recipe", recipes[i])
```
