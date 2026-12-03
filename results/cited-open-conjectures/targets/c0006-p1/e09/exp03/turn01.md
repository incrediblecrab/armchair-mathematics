```python
from itertools import combinations
from math import comb
from array import array

n = 29
V = range(n)
E = list(combinations(V, 2))
bits = [1 << i for i in range(len(E))]
index = {x: i for i, x in enumerate(bits)}
edge = [[0] * n for _ in V]
B = 0
for (i, j), x in zip(E, bits):
    edge[i][j] = edge[j][i] = x
    blue = j - i < 4
    if (i + 1, j + 1) in {(3, 5), (3, 6), (26, 29)}:
        blue = False
    if (i + 1, j + 1) in {(1, 29), (2, 6), (3, 29)}:
        blue = True
    if blue:
        B |= x
R = ((1 << len(E)) - 1) ^ B
blues = [x for x in bits if x & B]
assert len(blues) == 81

# For each exact blue support S, intersect the seed-red edges of its cycles.
repair = {}
hist = [0] * 9
for a, b, c, d, e, f, g, h in combinations(V, 8):
    C = (edge[a][b] | edge[b][c] | edge[c][d] | edge[d][e] |
         edge[e][f] | edge[f][g] | edge[g][h] | edge[a][h])
    S = C & B
    t = S.bit_count()
    hist[t] += 1
    if t <= 3:
        repair[S] = repair.get(S, R) & C

# A newly blue path must have had exactly one seed-red edge.
almost = {x: [] for x in bits if x & R}
seed_paths = 0
for a, b, c, d, e in combinations(V, 5):
    P = edge[a][e] | edge[b][e] | edge[b][d] | edge[c][d]
    r = P & R
    if not r:
        seed_paths += 1
    elif r.bit_count() == 1:
        almost[r].append(P & B)
assert hist[0] == seed_paths == 0
print("seed: blue edges, MC8 hits/tested, standard AP5 hits/tested:",
      len(blues), hist[0], sum(hist), seed_paths, comb(n, 5), flush=True)

# Cheap necessary AP filter: the deletions must hit even the first path for r.
unblocked = 0
cover = {x: 0 for x in blues}
for r, paths in almost.items():
    if not paths:
        unblocked |= r
    else:
        p = paths[0]
        while p:
            x = p & -p
            cover[x] |= r
            p ^= x

rows2, rows4 = array("H"), array("H")
pair = {}
for x, y in combinations(blues, 2):
    D = x | y
    q = repair.get(x, R) & repair.get(y, R) & repair.get(D, R)
    pair[D] = q
    if q == R:  # no newly red cycle; no blue path can arise by deletions
        rows2.extend((index[x], index[y]))

mc_valid = 0
for x, y, z in combinations(blues, 3):
    D = x | y | z
    q = pair[x | y] & pair[x | z] & pair[y | z] & repair.get(D, R)
    mc_valid += q.bit_count()
    q &= unblocked | cover[x] | cover[y] | cover[z]
    while q:
        r = q & -q
        q ^= r
        if all(D & p for p in almost[r]):
            rows4.extend((index[x], index[y], index[z], index[r]))

print("two deletions: tested, avoiding cores:", comb(81, 2), len(rows2) // 2)
print("three deletions + repair: triples, colourings, MC-free, avoiding cores:",
      comb(81, 3), comb(81, 3) * R.bit_count(), mc_valid, len(rows4) // 4,
      flush=True)

# Bit c represents core c. AND/OR therefore solve many independent link
# problems in parallel, without imposing any degree or edge-count bounds.
def link_tables(A, U):
    red = [[U ^ v for v in row] for row in A]
    pos = [[0] * n for _ in V]
    for i in V:
        order = list(range(i, n)) + list(range(i))
        prev = [U] + [0] * (n - 1)
        for t in range(1, 7):
            nxt = [0] * n
            for a in range(t - 1, n - 1):
                if prev[a]:
                    row = red[order[a]]
                    for b in range(a + 1, n):
                        nxt[b] |= prev[a] & row[order[b]]
            prev = nxt
        for j, m in zip(order, prev):
            pos[i][j] = m  # six red steps clockwise, i to j

    neg = [[0] * (n * n) for _ in range(n + 1)]
    def add(lo, hi, i, j, m):
        if m:
            k = n * i + j
            for gap in range(lo, hi):
                neg[gap][k] |= m

    for a, b, c, d in combinations(V, 4):
        ad, ac, bc, bd, cd = A[a][d], A[a][c], A[b][c], A[b][d], A[c][d]
        # Five possible sorted ranks of the new vertex in standard AP5.
        add(0, a + 1, d, d, ad & ac & bc)
        add(a + 1, b + 1, c, d, ad & bc)
        add(b + 1, c + 1, c, c, ad & bd & bc)
        add(c + 1, d + 1, b, c, ad & bd)
        add(d + 1, n + 1, a, b, bd & cd)
    return pos, neg

def sat_mask(pc, nc, U):
    # First recognize a positive clause contradicted by two negative units.
    unit = {i: m for i, j, m in nc if i == j}
    bad = 0
    for i, j, m in pc:
        bad |= m & unit.get(i, 0) & unit.get(j, 0)
    live = U ^ bad
    if not live:
        return 0

    # Transitive closure of each remaining 2-SAT implication graph.
    reach = [[0] * (2 * n) for _ in range(2 * n)]
    for i, j, m in pc:
        reach[n+i][j] |= live & m
        reach[n+j][i] |= live & m
    for i, j, m in nc:
        reach[i][n+j] |= live & m
        reach[j][n+i] |= live & m
    for k, row in enumerate(reach):
        targets = [(j, m) for j, m in enumerate(row) if m]
        for src in reach:
            v = src[k]
            if v:
                for j, m in targets:
                    src[j] |= v & m
    for i in V:
        bad |= reach[i][n+i] & reach[n+i][i]
    return U ^ bad

def certify(A, gap, cbit, pc, nc):
    from pysat.solvers import Minisat22
    clauses = [[i+1, j+1] for i, j, m in pc if m & cbit]
    clauses += [[-i-1, -j-1] for i, j, m in nc if m & cbit]
    with Minisat22(bootstrap_with=clauses) as solver:
        assert solver.solve()
        model = set(solver.get_model() or [])
    order = list(range(gap)) + [n] + list(range(gap, n))
    G = [[False] * 30 for _ in range(30)]
    mask = 0
    for k, (a, b) in enumerate(combinations(range(30), 2)):
        i, j = order[a], order[b]
        v = (min(i, j) + 1 in model) if n in (i, j) else bool(A[i][j] & cbit)
        G[a][b] = G[b][a] = v
        mask |= int(v) << k
    cycles = sum(not (G[a][b] or G[b][c] or G[c][d] or G[d][e] or
                      G[e][f] or G[f][g] or G[g][h] or G[h][a])
                 for a,b,c,d,e,f,g,h in combinations(range(30), 8))
    paths = sum(G[a][e] and G[e][b] and G[b][d] and G[d][c]
                for a,b,c,d,e in combinations(range(30), 5))
    assert cycles == paths == 0
    print("CERTIFIED [30] blue mask, lex pairs from bit 0:", hex(mask),
          "blue edges:", mask.bit_count(), "inserted rank:", gap + 1,
          "red MC8 hits/tested:", cycles, comb(30, 8),
          "standard blue AP5 hits/tested:", paths, comb(30, 5), flush=True)

got_witness = False
for width, rows in [(2, rows2), (4, rows4)]:
    N = len(rows) // width
    by_gap = [0] * 30
    extendible = 0
    for start in range(0, N, 8192):
        size = min(8192, N - start)
        U = (1 << size) - 1
        flips = [bytearray((size + 7) // 8) for _ in E]
        for c in range(size):
            off = (start + c) * width
            for k in rows[off:off+width]:
                flips[k][c >> 3] |= 1 << (c & 7)
        A = [[0] * n for _ in V]
        for k, (i, j) in enumerate(E):
            v = int.from_bytes(flips[k], "little") ^ (U if bits[k] & B else 0)
            A[i][j] = A[j][i] = v
        pos, neg = link_tables(A, U)
        any_gap = 0
        for gap, negrow in enumerate(neg):
            pc, nc = [], []
            for i, j in E:
                # The seven old cycle vertices start immediately after the gap
                # in cyclic order; that order determines which arc is eligible.
                m = pos[j][i] if i < gap <= j else pos[i][j]
                if m:
                    pc.append((i, j, m))
            for k, m in enumerate(negrow):
                if m:
                    i, j = divmod(k, n)
                    nc.append((i, j, m))
            sols = sat_mask(pc, nc, U)
            by_gap[gap] += sols.bit_count()
            any_gap |= sols
            if sols and not got_witness:
                certify(A, gap, sols & -sols, pc, nc)
                got_witness = True
        extendible += any_gap.bit_count()
    print("flips, cores, tested gaps, SAT gaps, extendible cores:",
          width, N, 30*N, sum(by_gap), extendible, flush=True)
    if extendible:
        print("SAT by insertion rank 1..30:", by_gap)
```
