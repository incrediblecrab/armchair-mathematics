```python
from itertools import combinations, product
from collections import defaultdict, Counter

def bits(x):
    while x:
        b = x & -x
        yield b.bit_length() - 1
        x ^= b

def mask(it):
    return sum(1 << i for i in it)

def transpose(rows):
    return tuple(mask(u for u, row in enumerate(rows) if row >> v & 1)
                 for v in range(len(rows)))

# A template is D[P], or the transpose of D[Q], on three consecutive pairs.
swap = [((x & 21) << 1) | ((x & 42) >> 1) for x in range(64)]
choices = [[x for x in range(64) if not (x >> (2*i) & 1)
            and x.bit_count() == d] for i, d in enumerate((3, 3, 4))]
templates = defaultdict(list)
assert len(list(product(*choices))) == 500
for reps in product(*choices):
    rows = tuple(r for x in reps for r in (x, swap[x]))
    cols = transpose(rows)
    key = tuple(5 - cols[i].bit_count() for i in (0, 2, 4))
    if all(1 <= d <= 3 for d in key):
        templates[key].append(rows)

# For each local cut X -> Y, store the bitset of templates with no crossing.
local = {}
for key, group in templates.items():
    unions = []
    for rows in group:
        a = [0] * 64
        for x in range(1, 64):
            b = x & -x
            a[x] = a[x ^ b] | rows[b.bit_length()-1]
        unions.append(a)
    cuts = [[] for _ in range(4)]
    for x, y in product(range(64), repeat=2):
        s = 6 - (x | y).bit_count()
        if x & y or s > 3:
            continue
        compatible = mask(i for i, a in enumerate(unions) if not (a[x] & y))
        if compatible:
            cuts[s].append((x, y, compatible))
    local[key] = cuts

def is_tree(edges):
    nbr = [set() for _ in range(6)]
    for q, p in edges:
        nbr[3+q].add(p)
        nbr[p].add(3+q)
    seen, todo = {0}, [0]
    while todo:
        for v in nbr[todo.pop()] - seen:
            seen.add(v)
            todo.append(v)
    return len(seen) == 6  # already has exactly five edges

trees = [e for e in combinations(product(range(3), repeat=2), 5) if is_tree(e)]
assert len(trees) == 81

# light_ok[x][y] lists signs for which no light arc goes from P-set x to Q-set y.
light_ok = [[[] for _ in range(64)] for _ in range(64)]
for x, t in product(range(64), range(4)):
    heads = mask(i ^ ((t >> (i//2)) & 1) for i in bits(x & 15))
    for y in range(64):
        if not heads & y:
            light_ok[x][y].append(t)

def heavy_cross(edges, x, y):
    tag = 0
    for j, (q, p) in enumerate(edges, 1):
        sheets = (x >> (2*q)) & (y >> (2*p)) & 3
        if sheets:
            if tag or sheets == 3:
                return -1
            tag = j
    return tag  # zero, or orbit of the unique individual crossing arc

hist = [0]*6
total = best = 0
example = None
for edges in trees:
    pk = tuple(sum(p == i for q, p in edges) for i in range(3))
    qk = tuple(sum(q == i for q, p in edges) for i in range(3))
    np, nq = len(templates[pk]), len(templates[qk])
    if not np or not nq:
        continue
    total += 4*np*nq
    full = (1 << (np*nq)) - 1
    block = (1 << nq) - 1
    repeat = full // block

    # Bit i*nq+j denotes completion (P-template i, Q-template j).
    pc = [[(x, y, sum(block << (i*nq) for i in bits(a))) for x, y, a in layer]
          for layer in local[pk]]
    qc = [[(y, x, a*repeat) for x, y, a in layer] for layer in local[qk]]
    hc = [[heavy_cross(edges, x, y) for y in range(64)] for x in range(64)]
    hits = [[0]*6 for _ in range(4)]
    for s in range(4):
        for xp, yp, pm in pc[s]:
            for xq, yq, qm in qc[3-s]:
                if not (xp | xq) or not (yp | yq):
                    continue
                tag = hc[xq][yp]
                if tag < 0:
                    continue
                rectangle = pm & qm
                for t in light_ok[xp][yq]:
                    hits[t][tag] |= rectangle

    for t, (bad, *critical) in enumerate(hits):
        levels = [full ^ bad] + [0]*5
        for c in critical:
            levels = [(a & ~c) | ((levels[j-1] & c) if j else 0)
                      for j, a in enumerate(levels)]
        assert sum(a.bit_count() for a in levels) == (full ^ bad).bit_count()
        for j, a in enumerate(levels):
            hist[j] += a.bit_count()
            if a and (example is None or j > best):
                best = j
                i, h = divmod((a & -a).bit_length()-1, nq)
                example = edges, t, templates[pk][i], templates[qk][h]

print("trees, sign assignments, degree-filtered completions:", len(trees), 4*len(trees), total)
print("not strongly 4-connected:", total-sum(hist))
print("strongly 4-connected:", sum(hist), "histogram for 0..5 critical heavy orbits:", hist)

# Independent definition-level verification of a best completion, deleting
# individual arcs (never both arcs of an orbit) and using all deletion sizes.
if example is not None:
    edges, t, P, B = example
    rows = list(P) + [r << 6 for r in transpose(B)]
    for i in range(4):
        rows[i] |= 1 << (6 + (i ^ ((t >> (i//2)) & 1)))
    heavy = set()
    for q, p in edges:
        for s in range(2):
            u, v = 6+2*q+s, 2*p+s
            rows[u] |= 1 << v
            heavy.add((u, v))
    cols = transpose(rows)
    degrees = [(r.bit_count(), c.bit_count()) for r, c in zip(rows, cols)]
    assert degrees == [(4,5)]*6 + [(5,4)]*6
    assert all(not (r >> u & 1) for u, r in enumerate(rows))
    deletions = [mask(z) for d in range(4) for z in combinations(range(12), d)]
    assert len(deletions) == 299

    def reach(adj, u, live):
        seen = todo = 1 << u
        while todo:
            b = todo & -todo
            new = adj[b.bit_length()-1] & live & ~seen
            todo = (todo ^ b) | new
            seen |= new
        return seen

    passed = Counter()
    for S in deletions:
        live = 4095 ^ S
        assert all(reach(rows, u, live) == live for u in bits(live))
        passed[S.bit_count()] += 1

    witnesses = {}
    for u, row in enumerate(rows):
        for v in bits(row):
            adj = rows.copy()
            adj[u] ^= 1 << v
            for S in deletions:
                if S & ((1 << u) | (1 << v)):
                    continue
                X = reach(adj, u, 4095 ^ S)
                if not X >> v & 1:
                    witnesses[u,v] = (S, X)
                    break
    arcs = {(u,v) for u,row in enumerate(rows) for v in bits(row)}
    assert (arcs-heavy) <= witnesses.keys()
    assert len(heavy & witnesses.keys()) == 2*best
    print("best critical heavy orbits:", best, "outmasks (bit v = head v):", rows)
    print("all-source reachability passes by deletion size:", dict(passed))
    print("individually dispensable heavy arcs in this completion:", sorted(heavy-witnesses.keys()))
    if best == 5:
        print("COUNTEREXAMPLE adjacency:", [list(bits(r)) for r in rows])
        print("degrees (out,in):", degrees)
        print("all 299 passing deletion masks:", deletions)
        print("every arc -> (deleted mask, sole-crossing tail-side mask):", witnesses)
```
