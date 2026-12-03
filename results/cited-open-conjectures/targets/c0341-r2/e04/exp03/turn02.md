```python
from itertools import combinations

edges = [(i, (i+1) % 5) for i in range(5)] + [(a, i) for a in (5, 6) for i in range(5)]
index = {frozenset(e): j for j, e in enumerate(edges)}
full = (1 << 15) - 1
def ids(mask):
    return [j for j in range(15) if mask >> j & 1]

branch = []
cuts = set()
for s in range(128):
    counts = [((s >> u) & 1) + ((s >> v) & 1) for u, v in edges]
    masks = [sum(1 << j for j, x in enumerate(counts) if x == i) for i in range(3)]
    branch.append((s.bit_count(), masks[0], masks[2], counts))
    cuts.add(masks[1])

survivors = set()
for p in range(full+1):
    alpha = max(size + (neither & ~p).bit_count()
                for size, neither, both, _ in branch if not (both & p))
    d = 22 - p.bit_count() - 2*alpha
    if d in (2, 3) and min((p ^ c).bit_count() for c in cuts) == d:
        survivors.add(p)

def orbit(p):
    images = set()
    for r in range(5):
        for sign in (-1, 1):
            for swap in range(2):
                f = [(r+sign*i) % 5 for i in range(5)] + [5+swap, 6-swap]
                images.add(sum(1 << index[frozenset((f[edges[j][0]], f[edges[j][1]]))]
                               for j in ids(p)))
    return images

cycles = {}
def walk(path, mask):
    v = path[-1]
    for j, (a, b) in enumerate(edges):
        if v not in (a, b): continue
        w = b if v == a else a
        if w == path[0] and len(path) >= 3 and path[1] < path[-1]:
            cycles[mask | (1 << j)] = tuple(path)
        elif w > path[0] and w not in path:
            walk(path + [w], mask | (1 << j))
for v in range(7):
    walk([v], 0)
assert len(cycles) == 151

while survivors:
    p = min(survivors)
    O = orbit(p)
    assert O <= survivors
    survivors -= O
    base = [2-((p >> j) & 1) for j in range(15)]
    odd = [c for c in cycles if (c & p).bit_count() % 2]
    # Two edge-disjoint odd cycles charge 2*(2k+3); every unused
    # edge still costs at least its template length.
    lower, a, b = max((sum(base[j] for j in ids(full ^ (a | b))), a, b)
                      for a, b in combinations(odd, 2) if not a & b)
    F = min((p ^ c for c in cuts), key=lambda x: (x.bit_count(), x))
    assert F.bit_count() == 2 and all(F & c for c in odd)
    g0 = min(sum(base[j] for j in ids(c)) for c in odd)
    L = [v + (max(0, 7-g0) if F >> j & 1 else 0) for j, v in enumerate(base)]
    g = min(sum(L[j] for j in ids(c)) for c in odd)
    n = sum(L)-8
    alpha = max(size + sum((max(0, ell-1-count)+1)//2 for ell, count in zip(L, counts))
                for size, _, _, counts in branch
                if all(ell != 1 or count < 2 for ell, count in zip(L, counts)))
    print("orbit size", len(O), "mask", p, "even edges", ids(full ^ p),
          "odd cycles (vertex order)", cycles[a], cycles[b],
          "unused base length", lower, "hitting edges", ids(F),
          "template odd girth", g0, "k=2 lengths", L,
          "(g,n,alpha,E,D)", (g, n, alpha, sum(L)-14, 2*n-5*alpha))
```
