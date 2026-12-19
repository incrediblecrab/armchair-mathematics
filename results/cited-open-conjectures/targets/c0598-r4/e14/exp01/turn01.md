```python
from itertools import combinations, combinations_with_replacement, permutations, product
from functools import cache
import numpy as np

def append_vertex(g, m):
    n = len(g)
    return tuple(a | (((m >> i) & 1) << n) for i, a in enumerate(g)) + (m,)

cycle = tuple((1 << ((i-1) % 6)) | (1 << ((i+1) % 6)) for i in range(6))

# Every labeled induced P6 containing the new vertex forbids one exact
# neighborhood on five old vertices. Generate these obstructions from paths.
pairs = tuple(combinations(range(5), 2))
bad = {}
for path in permutations(range(6)):
    edges = {tuple(sorted(e)) for e in zip(path, path[1:])}
    key = sum(1 << j for j, e in enumerate(pairs) if e in edges)
    m = sum(1 << i for i in range(5) if (i, 5) in edges)
    bad.setdefault(key, set()).add(m)

@cache
def cylinder(n, s, pattern):
    return sum(1 << m for m in range(1 << n)
               if all((m >> v ^ pattern >> i) & 1 == 0 for i, v in enumerate(s)))

def extensions(g):
    n = len(g)
    legal = (1 << (1 << n)) - 1
    for s in combinations(range(n), 5):
        key = sum(((g[s[i]] >> s[j]) & 1) << k for k, (i,j) in enumerate(pairs))
        for pattern in bad.get(key, ()):
            legal &= ~cylinder(n, s, pattern)
    return tuple(m for m in range(1 << n) if legal >> m & 1)

class Board:
    def __init__(self, g):
        self.n = n = len(g)
        self.full = (1 << n) - 1
        self.cs = list(combinations_with_replacement(range(n), 3))
        self.ix = {c:i for i,c in enumerate(self.cs)}
        self.dm = np.array([sum(1 << x for x in set(c)) for c in self.cs], dtype=np.uint16)
        cl = [a | 1 << i for i,a in enumerate(g)]
        self.nb = np.zeros(1 << n, dtype=np.uint16)
        for m in range(1, 1 << n):
            b = m & -m
            self.nb[m] = int(self.nb[m ^ b]) | cl[b.bit_length()-1]
        self.safe = self.full ^ self.nb[self.dm]
        lists = [tuple(j for j in range(n) if a >> j & 1) for a in cl]
        moves, starts = [], []
        for a,b,c in self.cs:
            starts.append(len(moves))
            moves.extend(sorted({self.ix[tuple(sorted(t))]
                                 for t in product(lists[a], lists[b], lists[c])}))
        self.mv = np.array(moves, dtype=np.intp)
        self.starts = np.array(starts, dtype=np.intp)
        self.roots = ((self.ix[(1,2,3)], 5), (self.ix[(0,1,3)], 6))

    def exterior(self, masks):
        # For each destination D, take the union of all possible unnamed
        # reply masks disjoint from D. There is NO limit on multiplicities.
        u = np.zeros(1 << self.n, dtype=np.uint16)
        m = np.array(masks, dtype=np.intp)
        u[m] = m
        for i in range(self.n):
            h = 1 << i
            a = u.reshape(-1, 2*h)
            a[:, h:] |= a[:, :h]
        return u[self.full ^ self.dm]

    def rows(self, exits):
        w = [self.safe]
        for e in exits:
            ready = self.nb[w[-1]] | e
            w.append(w[-1] & np.bitwise_and.reduceat(ready[self.mv], self.starts))
        return w

    def lasts(self, w):
        return tuple(max((j for j,z in enumerate(w) if int(z[i]) >> r & 1), default=-1)
                     for i,r in self.roots)

first = [m for m in extensions(cycle) if m & 32 and not m & 11]
print("P6-free safe first-reply masks:", first)
assert first == [36, 52]

for first_mask, depth in [(36,11), (52,5)]:
    g = append_vertex(cycle, first_mask)
    root = Board(g)
    domain = set(extensions(g))
    print("first mask, required joint depth, initial domain:", first_mask, depth, len(domain))
    assert len(domain) == {36:88, 52:86}[first_mask]
    children = {}
    for m in sorted(domain):
        h = append_vertex(g, m)
        b = Board(h)
        projection = np.array([b.ix[c] for c in root.cs], dtype=np.intp)
        children[m] = b, extensions(h), projection
    while True:
        # Conditional on BOTH positions surviving to depth, a vertex type
        # cannot occur if naming an arbitrary vertex of that type refutes this.
        dead = set()
        exits = [np.zeros(len(root.cs), dtype=np.uint16) for _ in range(depth)]
        for m in sorted(domain):
            b, ext, projection = children[m]
            allowed = [x for x in ext if (x & 127) in domain]
            w = b.rows([b.exterior(allowed)] * depth)
            if min(b.lasts(w)) < depth:
                dead.add(m)
                continue
            for j in range(depth):
                # If an unnamed reply is actually played, name that vertex.
                # It must survive the remaining j rounds in its named board.
                exits[j] |= ((w[j][projection] >> 7) & 1) * m
        root_w = root.rows(exits)
        ds = root.lasts(root_w)
        print("  domain, impossible singleton types, root last levels (capped):",
              len(domain), len(dead), ds)
        if min(ds) < depth:
            print("  joint survival excluded without naming a second extra vertex")
            break
        if not dead:
            print("  unresolved singleton domain:", sorted(domain))
            break
        domain -= dead
```
