```python
from collections import Counter, defaultdict
from itertools import combinations, product

def vertices(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit

def reach(rows, live, root):
    seen = pending = 1 << root
    while pending:
        bit = pending & -pending
        new = rows[bit.bit_length() - 1] & live & ~seen
        seen |= new
        pending = (pending ^ bit) | new
    return seen

def witness(rows, u, v, lives, full):
    # When D-S is strong, deleting uv breaks it iff u can no longer reach v.
    cut = rows.copy()
    assert cut[u] & (1 << v)
    cut[u] ^= 1 << v
    for live in lives:
        U = reach(cut, live, u)
        if not (U & (1 << v)):
            return full ^ live, U
    return None

def reach_tree(rows, live, root, reverse):
    seen, queue, tree = 1 << root, [root], []
    for u in queue:
        for v in vertices(rows[u] & live & ~seen):
            seen |= 1 << v
            queue.append(v)
            tree.append((v, u) if reverse else (u, v))
    assert seen == live and len(tree) == live.bit_count() - 1
    return tree

def search(k):
    m, n = k + 1, 2*k + 2
    full = (1 << n) - 1
    lives = [L for L in range(1, full + 1) if (full ^ L).bit_count() < k]
    roots = [(L, (L & -L).bit_length() - 1) for L in lives]
    eligible = {(u, v): [L for L in lives if L & (1 << u) and L & (1 << v)]
                for u in range(n) for v in range(n) if u != v}

    maps = defaultdict(list)
    for f in product(*[[j for j in range(m) if j != i] for i in range(k)]):
        maps[tuple(1 + f.count(j) for j in range(m))].append(f)

    trees = candidates = 0
    hist = Counter()
    first_hit = None
    # X = 0,...,m-1; Y = m,...,2m-1. Fix i -> m+i for i < k.
    forward = [(i, m+i) for i in range(k)]
    for T in combinations(product(range(m), repeat=2), 2*m - 1):
        parent = list(range(n))
        def find(i):
            while parent[i] != i:
                i = parent[i]
            return i

        dx, dy = [0]*m, [0]*m
        for x, y in T:
            a, b = find(x), find(m+y)
            if a == b:
                break
            parent[a] = b
            dx[x] += 1
            dy[y] += 1
        else:
            # An acyclic graph on 2m vertices with 2m-1 edges is a tree.
            trees += 1
            heavy = [(m+y, x) for x, y in T]
            for fx, fy in product(maps.get(tuple(dx), ()), maps.get(tuple(dy), ())):
                internal_x = [(i,j) for i,j in product(range(m), repeat=2)
                              if i != j and not (i < k and fx[i] == j)]
                internal_y = [(m+i,m+j) for i,j in product(range(m), repeat=2)
                              if i != j and not (j < k and fy[j] == i)]
                arcs = forward + heavy + internal_x + internal_y
                out, inc = [0]*n, [0]*n
                for u, v in arcs:
                    out[u] |= 1 << v
                    inc[v] |= 1 << u
                degrees = [(inc[i].bit_count(), out[i].bit_count()) for i in range(n)]
                assert degrees == [(k+1,k)]*m + [(k,k+1)]*m
                candidates += 1
                if not all(reach(out,L,r) == L and reach(inc,L,r) == L for L,r in roots):
                    continue
                critical = sum(witness(out,u,v,eligible[u,v],full) is not None
                               for u,v in heavy)
                hist[critical] += 1
                if critical == len(heavy) and first_hit is None:
                    first_hit = sorted(arcs), out, inc, degrees

    assert trees == m**(2*k)
    assert candidates == {2:49, 3:12544}[k]
    print(dict(k=k, n=n, spanning_trees=trees, fixed_matching_candidates=candidates,
               failed_connectivity=candidates-sum(hist.values()), strongly_k=sum(hist.values()),
               critical_heavy_arc_histogram=dict(sorted(hist.items())),
               minimally_strongly_k=hist[2*k+1]), flush=True)

    if first_hit is not None:
        arcs, out, inc, degrees = first_hit
        print("HIT: arcs =", arcs, "degree pairs (in,out) by vertex =", degrees)
        for L, r in roots:
            print("S, root, out-tree, in-tree:", list(vertices(full ^ L)), r,
                  reach_tree(out,L,r,False), reach_tree(inc,L,r,True))
        for u, v in arcs:
            S, U = witness(out,u,v,eligible[u,v],full)
            W = full ^ (U | S)
            assert U and W and not (S & U) and S.bit_count() < k
            assert [(a,b) for a,b in arcs if U & (1 << a) and W & (1 << b)] == [(u,v)]
            print("arc, S, U:", (u,v), list(vertices(S)), list(vertices(U)))

for k in (2, 3):
    search(k)
```
