```python
from collections import Counter, defaultdict
from itertools import combinations, permutations, product
import networkx as nx

# If the rings have a <= b eligible gaps and b >= 6, at least
# a*(b-4) pairs work. Enumerate just the small cases needed below.
n = 17
hist = Counter()
signatures = defaultdict(set)

def visit(w, open_gaps):
    if len(w) == n:
        if w[-1] == w[0]:
            return
        masks = [set(range(4)) - {w[(i+k) % n] for k in (-1, 0, 1, 2)}
                 for i in range(n)]
        t = sum(bool(m) for m in masks)
        if t <= 5:
            hist[t] += 1
            signatures[t].add(tuple(sorted(
                (w.count(c), masks.count({c})) for c in range(4))))
        return
    for c in range(4):
        if c != w[-1]:
            g = open_gaps + (len(w) >= 3 and len(set(w[-3:] + [c])) < 4)
            if g <= 5:
                visit(w + [c], g)

visit([0, 1], 0)
print("All normalized words with at most five eligible gaps:", sorted(hist.items()))
bounds = {}
for a in sorted(hist):
    for b in sorted(t for t in hist if t >= a):
        bounds[a, b] = min(
            a*b - sum(min(x*y, 4*x, 4*y) for (_, x), (_, y) in zip(A, B))
            for A in signatures[a] for B0 in signatures[b] for B in permutations(B0)
            if all(f == g for (f, _), (g, _) in zip(A, B)))
print("Certified lower bounds by (a,b):", bounds)
assert min(hist) == 3 and min(bounds.values()) == 6

# Check sharpness for a fixed spoke coloring directly in the full line
# graph. Identity is used only to attain the bound, not as the census seed.
w = (3, 0, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2)
E = ([(i, (i+1) % n) for i in range(n)] +
     [(n+i, n+(i+1) % n) for i in range(n)] +
     [(i, n+i) for i in range(n)])
L = nx.Graph()
L.add_nodes_from(range(len(E)))
L.add_edges_from((i, j) for i, j in combinations(range(len(E)), 2)
                 if set(E[i]).intersection(E[j]))
D = dict(nx.all_pairs_shortest_path_length(L))
assert all(w[i] != w[j] or D[2*n+i][2*n+j] >= 3
           for i, j in combinations(range(n), 2))
avail = [set(range(4)) - {w[s] for s in range(n) if D[e][2*n+s] <= 2}
         for e in range(2*n)]
good = {}
for i, j in product(range(n), repeat=2):
    for c, d in product(sorted(avail[i]), sorted(avail[n+j])):
        if c != d or D[i][n+j] >= 3:
            good[i, j] = (c, d)
            break
print("Successful gap pairs for sharpness witness:", sorted(good))
assert len(good) == 6

(i, j), (c, d) = min(good.items())
C = [None]*(2*n) + [2+s for s in w]
for offset, gap, chosen in [(0, i, c), (n, j, d)]:
    C[offset+gap] = 2+chosen
    for k in range(1, n):
        C[offset+(gap+k) % n] = (k-1) % 2
mins = [min(D[e][f] for e, f in combinations(range(len(E)), 2)
            if C[e] == C[f] == s) for s in range(6)]
assert all(d >= (2 if s < 2 else 3) for s, d in enumerate(mins))
print("51-edge coloring (outer | inner | spokes):",
      " | ".join("".join(map(str, C[k:k+n])) for k in (0, n, 2*n)))
print("Minimum full-line distances by color 0..5:", mins)
```
