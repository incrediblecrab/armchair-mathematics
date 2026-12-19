```python
from collections import defaultdict, Counter
from itertools import combinations, product

V = range(8)
FULL = 255
members = [tuple(i for i in V if m & (1 << i)) for m in range(256)]
keeps = [FULL ^ s for s in range(256) if s.bit_count() <= 2]
assert len(keeps) == 37

def transpose(rows):
    return tuple(sum(1 << i for i, row in enumerate(rows) if row & (1 << j))
                 for j in range(len(rows)))

# A = 0..3, B = 4..7; the fixed matching is 0->4, 1->5, 2->6.
# Index the internal choices by the tree degrees needed for high semidegree 4.
Arows, Brows = defaultdict(list), defaultdict(list)
for omit in product(*[[j for j in range(4) if i != j] for i in range(3)]):
    internal = tuple((15 ^ (1 << i)) ^ ((1 << omit[i]) if i < 3 else 0)
                     for i in range(4))
    key = tuple(1 + omit.count(i) for i in range(4))
    Arows[key].append(tuple(row | ((1 << (4+i)) if i < 3 else 0)
                            for i, row in enumerate(internal)))
    Brows[key].append(tuple(row << 4 for row in transpose(internal)))
assert sum(map(len, Arows.values())) == sum(map(len, Brows.values())) == 27

def is_tree(edges):
    parent = list(V)
    def root(x):
        while x != parent[x]:
            x = parent[x]
        return x
    for u, v in edges:
        x, y = root(u), root(v)
        if x == y:
            return False
        parent[x] = y
    return True  # seven acyclic edges on eight vertices

def union_table(rows):
    t = [0] * 256
    for m in range(1, 256):
        bit = m & -m
        t[m] = t[m ^ bit] | rows[bit.bit_length()-1]
    return t

def reaches_all(t, keep):
    seen = keep & -keep
    while seen != keep:
        nxt = seen | (t[seen] & keep)
        if nxt == seen:
            return False
        seen = nxt
    return True

cross = tuple(product(range(4, 8), range(4)))
eligible = {(u, v): [m for m in keeps if m & (1 << u) and m & (1 << v)]
            for u, v in cross}

def separator(rows, t, u, v):
    ub, vb = 1 << u, 1 << v
    reduced_row = rows[u] ^ vb
    for keep in eligible[u, v]:
        seen = ub
        while True:
            # Only u's row changes in D-uv; u is always in seen.
            nxt = seen | (keep & (reduced_row | t[seen ^ ub]))
            if nxt & vb:
                break
            if nxt == seen:
                return FULL ^ keep
            seen = nxt
    return None

trees = degree_ok = 0
hist = Counter()
best_score = -1
for edges in combinations(cross, 7):
    if not is_tree(edges):
        continue
    trees += 1
    tree_rows = tuple(sum(1 << v for u, v in edges if u == b) for b in range(4, 8))
    adeg = tuple(sum(v == a for u, v in edges) for a in range(4))
    bdeg = tuple(r.bit_count() for r in tree_rows)
    for ar, br in product(Arows[adeg], Brows[bdeg]):
        rows = ar + tuple(x | y for x, y in zip(br, tree_rows))
        rev = transpose(rows)
        assert tuple(r.bit_count() for r in rows) == (3,)*4 + (4,)*4
        assert tuple(r.bit_count() for r in rev) == (4,)*4 + (3,)*4
        degree_ok += 1
        out, inc = union_table(rows), union_table(rev)
        if not all(reaches_all(out, m) and reaches_all(inc, m) for m in keeps):
            continue
        witnesses = {e: separator(rows, out, *e) for e in edges}
        score = sum(s is not None for s in witnesses.values())
        hist[score] += 1
        if score > best_score:
            best_score = score
            best = rows, witnesses

assert trees == 4096
print("trees, raw configurations, degree-compatible, strongly 3-connected:",
      trees, trees * 27**2, degree_ok, sum(hist.values()))
print("critical tree arcs -> graph count:", {i: hist[i] for i in range(8)})
if best_score >= 0:
    rows, witnesses = best
    print("maximum:", best_score)
    print("out-neighbors:", {u: members[rows[u]] for u in V})
    print("tree arc -> separator (None means removable):",
          {e: None if s is None else members[s] for e, s in witnesses.items()})

if best_score == 7:
    def bfs_tree(rows, keep, reverse=False):
        root = members[keep][0]
        queue, seen, tree = [root], 1 << root, []
        for u in queue:
            for v in members[rows[u] & keep & ~seen]:
                seen |= 1 << v
                queue.append(v)
                tree.append((v, u) if reverse else (u, v))
        assert seen == keep
        return tree
    rev = transpose(rows)
    for m in keeps:
        print("deleted, out-tree, in-tree:", members[FULL ^ m],
              bfs_tree(rows, m), bfs_tree(rev, m, reverse=True))
```
