```python
from itertools import combinations, permutations
from hashlib import sha256

V = tuple(range(8))
E = tuple((u, v) for u in V for v in V if u != v)
idx = {e: j for j, e in enumerate(E)}
faults = [s for t in range(3) for s in combinations(range(24), t)]
examples = [
    [14, 81, 67, 176, 200, 152, 38, 37],
    [200, 164, 50, 81, 200, 19, 38, 44],
    [144, 17, 81, 18, 35, 202, 172, 108],
    [48, 48, 200, 50, 162, 82, 141, 77],
]

def minimal(cs):
    keep = []
    for c in sorted(cs, key=lambda a: (a.bit_count(), a)):
        if not any(d & c == d for d in keep):
            keep.append(c)
    return tuple(keep)

def mask(xs):
    return sum(1 << x for x in xs)

def submasks(b):
    a = b
    while True:
        yield a
        if not a:
            break
        a = (a - 1) & b

cross = {(a, b): sum(1 << idx[u, v] for u in V if (a >> u) & 1
                      for v in V if (b >> v) & 1)
         for a in range(256) for b in submasks(255 ^ a)}

def local_cuts(I, O):
    cs = set()
    for u in range(1, 256):
        for P, reverse in ((O, False), (I, True)):
            t = (mask(P) & u).bit_count()
            if t > 2:
                continue
            for s in combinations([x for x in V if not (u >> x) & 1], 2-t):
                w = 255 ^ (u | mask(s))
                cs.add(cross[w, u] if reverse else cross[u, w])
    return minimal(cs)

# Derive clauses independently from the definition on 24 vertices. Only
# chamber 0 is variable; the other two complete chambers stay internally
# strong and hence cannot be split by a cut with no surviving fixed arc.
def global_cuts(O, matching):
    cs = set()
    for s in faults:
        alive = ((1 << 24) - 1) ^ mask(s)
        a = alive & 255
        exits = mask(o for o, i in zip(O, matching)
                     if alive >> o & 1 and alive >> (8+i) & 1)
        entries = mask(i for o, i in zip(O, matching)
                       if alive >> (16+o) & 1 and alive >> i & 1)
        # Chamber 1 -> chamber 2 always has a surviving matching edge.
        assert any(alive >> (8+o) & 1 and alive >> (16+i) & 1
                   for o, i in zip(O, matching))
        for u in submasks(a):
            w = a ^ u
            for b, c in ((0, 0), (0, 1), (1, 1)):
                if not (u or b or c) or not (w or not b or not c):
                    continue
                if (not b and u & exits) or (c and w & entries):
                    continue
                cs.add(cross[u, w])
    assert 0 not in cs
    return minimal(cs)

def tree(adj, root, s, missing=None):
    parent = [-2] * 24
    parent[root] = -1
    queue = [root]
    for u in queue:
        for v in adj[u]:
            if parent[v] == -2 and v not in s and (u, v) != missing:
                parent[v] = u
                queue.append(v)
    return tuple(parent)

def checked_tree(adj, parent, root, s):
    assert parent[root] == -1
    for v in range(24):
        if v in s:
            assert parent[v] == -2
            continue
        x, seen = v, set()
        while x != root:
            assert x not in seen and x not in s
            seen.add(x)
            p = parent[x]
            assert p >= 0 and x in adj[p]
            x = p

for q, rows in enumerate(examples):
    I = (0, 1, 2)
    O = tuple(range(q)) + tuple(range(3, 6-q))
    local = local_cuts(I, O)
    matchings = list(permutations(I))
    for matching in matchings:
        assert global_cuts(O, matching) == local
    g = sum(1 << j for j, (u, v) in enumerate(E) if rows[u] >> v & 1)
    assert all(c & g for c in local)
    assert all(any(c & g == 1 << j for c in local)
               for j in range(56) if g >> j & 1)
    A = {(8*c+u, 8*c+v) for c in range(3) for u, v in E if rows[u] >> v & 1}
    A.update((8*c+o, 8*((c+1) % 3)+i) for c in range(3) for o, i in zip(O, I))
    adj = [sorted(v for u, v in A if u == x) for x in range(24)]
    rev = [sorted(u for u, v in A if v == x) for x in range(24)]
    joints = [x for x in range(24) if len(adj[x]) == len(rev[x]) == 3]
    assert len(joints) == 6
    trees = {}
    for s in faults:
        root = next(x for x in range(24) if x not in s)
        pair = tuple(tree(a, root, s) for a in (adj, rev))
        for a, p in zip((adj, rev), pair):
            checked_tree(a, p, root, s)
        trees[s] = pair
    blockers, heavy = {}, {}
    for e in sorted(e for e in A if e[0] < 8):
        u, v = e
        if len(adj[u]) == 3:
            s = tuple(x for x in adj[u] if x != v)
        elif len(rev[v]) == 3:
            s = tuple(x for x in rev[v] if x != u)
        else:
            s = next(s for s in faults if u not in s and v not in s
                     and tree(adj, u, s, e)[v] == -2)
            heavy[e] = s
        for c in range(3):
            a, b = (u+8*c) % 24, (v+8*c) % 24
            sc = tuple(sorted((x+8*c) % 24 for x in s))
            assert len(sc) <= 2 and a not in sc and b not in sc
            assert tree(adj, a, sc, (a, b))[b] == -2
            blockers[a, b] = sc
    assert set(blockers) == A
    digest = sha256(bytes(x+2 for s in faults for p in trees[s] for x in p)).hexdigest()
    print("overlap, matching checks, exact cut clauses:", q, len(matchings), len(local))
    print("arcs, joint labels, checked trees, checked blockers:",
          len(A), joints, 2*len(trees), len(blockers))
    print("tree digest:", digest, "heavy representatives and blockers:", heavy, flush=True)
```
