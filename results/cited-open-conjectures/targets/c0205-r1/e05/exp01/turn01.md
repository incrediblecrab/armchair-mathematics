```python
from itertools import product, combinations
import networkx as nx

def patterns(rows, cols):
    ans = []
    for p in product(range(0, 16, 2), range(16), range(16), range(0, 16, 2)):
        a, b, c, d = map(int.bit_count, p)
        if (a+b, c+d) == rows and (a+c, b+d) == cols:
            ans.append(p)
    return ans

def bits(m):
    while m:
        z = m & -m
        yield z.bit_length() - 1
        m ^= z

# For each partition L,S,R of one eight-vertex side, record the bitset
# of internal patterns with no arc from L to R.
def side_cuts(pats):
    full = (1 << len(pats)) - 1
    avoid = [[sum(1 << j for j, p in enumerate(pats)
                  if not (p[2*(u//4) + v//4] & (1 << ((v-u) % 4))))
              for v in range(8)] for u in range(8)]
    ans = [[], [], []]
    for S in range(256):
        if S.bit_count() > 2:
            continue
        alive = 255 ^ S
        L = alive
        while True:
            R = alive ^ L
            valid = full
            for u in bits(L):
                for v in bits(R):
                    valid &= avoid[u][v]
                if not valid:
                    break
            if valid:
                ans[S.bit_count()].append((L, R, valid))
            if not L:
                break
            L = (L-1) & alive
    return ans

def rot(m, s):
    return ((m << s) | (m >> (4-s))) & 15

X = [patterns((3-int(a == 0), 3-int(a == 1)), (3, 2)) for a in range(2)]
Y = [patterns((2, 3), (3-int(b == 0), 3-int(b == 1))) for b in range(2)]
XC, YC = list(map(side_cuts, X)), list(map(side_cuts, Y))

# Category 0: empty crossing (not strongly 3-connected).
# Categories 1,2,3: sole crossing is respectively 00,01,11 at sheet 0.
kind = {0: 0, 1: 1, 16: 2, 256: 3}
def classify(a, b, s):
    rectangles = [{} for _ in range(4)]
    for dx, xcuts in enumerate(XC[a]):
        for lx, rx, xp in xcuts:
            match_heads = rot((lx >> (4*a)) & 15, s) << (4*b)
            x0, x1 = rx & 15, rx >> 4
            for dy in range(3-dx):
                for ly, ry, yp in YC[b][dy]:
                    if match_heads & ry or not (lx | ly) or not (rx | ry):
                        continue
                    y0, y1 = ly & 15, ly >> 4
                    h = (y0 & x0) | ((y0 & x1) << 4) | ((y1 & x1) << 8)
                    k = kind.get(h)
                    if k is not None:
                        tab = rectangles[k]
                        tab[xp] = tab.get(xp, 0) | yp
    rows = [[0] * len(X[a]) for _ in range(4)]
    for row, tab in zip(rows, rectangles):
        for xp, yp in tab.items():
            for i in bits(xp):
                row[i] |= yp
    return rows

totals = [0]*8
tested = 0
best_score = -1
best = None
print("internal pattern counts X[a], Y[b]:", list(map(len, X)), list(map(len, Y)))
print("a b s | tested | strongly 3-connected by critical-orbit mask 0..7 (bits 00,01,11)")
for a, b, s in product(range(2), range(2), range(4)):
    bad, *crit = classify(a, b, s)
    full_y = (1 << len(Y[b])) - 1
    hist = [0]*8
    for i, badrow in enumerate(bad):
        for m in range(8):
            w = full_y & ~badrow
            for j in range(3):
                w &= crit[j][i] if m & (1 << j) else ~crit[j][i]
            hist[m] += w.bit_count()
            if w and m.bit_count() > best_score:
                best_score = m.bit_count()
                best = (a, b, s, X[a][i], Y[b][next(bits(w))], m)
    n = len(X[a])*len(Y[b])
    assert n == sum(hist) + sum(w.bit_count() for w in bad)
    tested += n
    totals = [x+y for x, y in zip(totals, hist)]
    print(a, b, s, "|", n, "|", *hist, flush=True)
print("TOTAL tested, strong, mask histogram, maximum:", tested, sum(totals), totals, best_score)

# Independent direct check of the best graph, using actual vertex and arc
# deletions. Number vertices 4*t+i in type order X0,X1,Y0,Y1.
if best is not None:
    a, b, s, px, py, m = best
    G = nx.DiGraph()
    G.add_nodes_from(range(16))
    def orbit(t, h, d):
        G.add_edges_from((4*t+i, 4*h+((i+d) % 4)) for i in range(4))
    for base, p in ((0, px), (2, py)):
        for t, h in product(range(2), repeat=2):
            for d in bits(p[2*t+h]):
                orbit(base+t, base+h, d)
    representatives = [(8, 0), (8, 4), (12, 4)]
    for u, v in representatives:
        orbit(u//4, v//4, 0)
    orbit(a, 2+b, s)
    assert all((G.out_degree(v), G.in_degree(v)) == ((3,4) if v < 8 else (4,3))
               for v in G)
    sets = [S for k in range(3) for S in combinations(range(16), k)]
    alive = [set(G)-set(S) for S in sets]
    passed = sum(nx.is_strongly_connected(G.subgraph(A)) for A in alive)
    assert passed == len(sets) == 137
    print("best (a,b,s), internal shift lists in order 00,01,10,11, mask:",
          (a,b,s), [list(bits(w)) for w in px], [list(bits(w)) for w in py], m)
    print("original deletion sets passed:", passed)
    critical = set()
    for u, v in list(G.edges):
        G.remove_edge(u, v)
        witness = next((S for S, A in zip(sets, alive)
                        if u in A and v in A and not nx.has_path(G.subgraph(A), u, v)), None)
        if witness is not None:
            critical.add((u,v))
        if (u,v) in representatives:
            if witness is not None:
                print("representative", (u,v), "separator", witness)
            else:
                paths = list(nx.node_disjoint_paths(G, u, v, cutoff=3))
                assert len(paths) == 3
                print("representative", (u,v), "bypasses", paths)
        G.add_edge(u, v)
    assert sum(1 << j for j, e in enumerate(representatives) if e in critical) == m
    assert len(critical) == 44 + 4*best_score
    print("critical arcs / total arcs:", len(critical), "/", G.number_of_edges())
```
