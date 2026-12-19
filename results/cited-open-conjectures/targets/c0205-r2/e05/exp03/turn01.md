```python
from itertools import product, combinations
from collections import Counter

w = (2, 2, 2, 1, 1)
groups = ((0, 1), (2, 3), (4, 5), (6,), (7,),
          (8, 9), (10, 11), (12, 13), (14,), (15,))
W = w + w
ALL = (1 << 16) - 1
deletions = [sum(1 << v for v in S) for d in range(4)
             for S in combinations(range(16), d)]

# On X enumerate outgoing rows; on Y enumerate incoming rows.
# The marked double uses two light arcs per vertex, and each single uses one.
rows = [[m for m in range(32) if not (m >> i & 1)
         and sum(w[j] for j in range(5) if m >> j & 1) == need]
        for i, need in enumerate((2, 4, 4, 3, 3))]
row_tables = []
for r in product(*rows):
    cols = tuple(sum(w[i] for i in range(5) if r[i] >> j & 1)
                 for j in range(5))
    edges = tuple((i, j) for i in range(5) for j in range(5) if r[i] >> j & 1)
    row_tables.append((cols, edges))

def completions(base):
    return [edges for cols, edges in row_tables
            if all(a + b >= 5 for a, b in zip(base, cols))]

def reachable(adj, start, deleted):
    seen = 0
    todo = 1 << start
    while todo:
        b = todo & -todo
        todo ^= b
        seen |= b
        todo |= adj[b.bit_length() - 1] & ~(deleted | seen)
    return seen

def strong(adj, rev, deleted):
    live = ALL ^ deleted
    start = (live & -live).bit_length() - 1
    return (reachable(adj, start, deleted) == live
            and reachable(rev, start, deleted) == live)

# Singletons 3 on both sides are the internal vertices of the heavy path;
# the missing singleton pair is Y4 -> X4. Double 0 carries the light bundle.
# Only doubles 1 and 2 can still be permuted on either side.
attachments = [a for a in product((3, 4), repeat=3) if a[1] <= a[2]]
stage = Counter()
tree_sets = [set() for _ in range(4)]
connectivity = Counter()
fixed_cut = Counter()
for ax, ay in product(attachments, repeat=2):
    tree = (ax.count(3), ay.count(3))
    H = {(8, 3), (8, 4), (9, 3)}
    H.update((5 + ax[i], i) for i in range(3))
    H.update((5 + i, ay[i]) for i in range(3))
    assert sum(W[u] * W[v] for u, v in H) == 15
    xs = completions([sum(W[u] for u, v in H if v == j) for j in range(5)])
    ys = completions([sum(W[v] for u, v in H if u == 5+j) for j in range(5)])
    for flip in range(2):
        F = {(0, 5), (3, 8 + flip), (4, 9 - flip)}
        stage["tree/light classes"] += 1
        tree_sets[0].add(tree)
        if xs and ys:
            stage["degree-feasible tree/light classes"] += 1
            tree_sets[1].add(tree)
        strong_class = minimal_class = False
        for ex, ey in product(xs, ys):
            stage["degree-feasible completions (residual labels retained)"] += 1
            bundles = H | F | set(ex) | {(5+j, 5+i) for i, j in ey}
            arcs = sorted((u, v) for i, j in bundles
                          for u in groups[i] for v in groups[j])
            adj, rev = [0]*16, [0]*16
            for u, v in arcs:
                adj[u] |= 1 << v
                rev[v] |= 1 << u
            assert all(adj[x].bit_count() == 4 and rev[x].bit_count() >= 5
                       for x in range(8))
            assert all(rev[y].bit_count() == 4 and adj[y].bit_count() >= 5
                       for y in range(8, 16))
            cut = (1 << 8) | (1 << 9)
            fixed_cut[reachable(adj, 0, cut)] += 1
            bad = next((s for s in deletions if not strong(adj, rev, s)), None)
            if bad is not None:
                connectivity[bad.bit_count()] += 1
                continue
            connectivity[4] += 1  # upper bound from outdegree four
            strong_class = True
            witnesses = {}
            for u, v in arcs:
                adj[u] ^= 1 << v
                s = next((s for s in deletions
                          if not s & ((1 << u) | (1 << v))
                          and not reachable(adj, u, s) & (1 << v)), None)
                adj[u] ^= 1 << v
                if s is None:
                    break
                witnesses[u, v] = tuple(i for i in range(16) if s >> i & 1)
            else:
                minimal_class = True
                print("HIT: expanded arcs, deletion sets tested, arc witnesses:",
                      arcs, len(deletions), witnesses)
        if strong_class:
            stage["strong tree/light classes"] += 1
            tree_sets[2].add(tree)
        if minimal_class:
            stage["minimal strong tree/light classes"] += 1
            tree_sets[3].add(tree)

print("Counts:", dict(stage))
print("Unmarked heavy-tree counts (all / degree / strong / minimal):",
      [len(t) for t in tree_sets])
print("Degree-feasible trees (numbers of doubles attached to each center):",
      sorted(tree_sets[1]))
print("Exact vertex connectivity of degree-feasible completions:", dict(connectivity))
print("Reachable from 0 after deleting marked Y double {8,9}:",
      {tuple(i for i in range(16) if m >> i & 1): c for m,c in fixed_cut.items()})
```
