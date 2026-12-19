```python
from itertools import permutations, combinations
from collections import defaultdict, Counter
from math import comb
from time import monotonic

def closure(n, gens):
    identity = tuple(range(n))
    seen, order = {identity}, [identity]
    for p in order:
        for g in gens:
            z = tuple(g[i] for i in p)
            if z not in seen:
                seen.add(z)
                order.append(z)
    return order

def mul8(a, b):
    c = 0
    while b:
        if b & 1:
            c ^= a
        a = (a << 1) ^ (11 if a & 4 else 0)
        b >>= 1
    return c

def even(p):
    return sum(a > b for a, b in combinations(p, 2)) % 2 == 0

H = closure(9, [
    tuple(x ^ 1 for x in range(8)) + (8,),
    tuple(mul8(2, x) for x in range(8)) + (8,),
    (8,) + tuple(next(y for y in range(1, 8) if mul8(x, y) == 1) for x in range(1, 8)) + (0,),
    tuple(mul8(x, x) for x in range(8)) + (8,),
])
by3 = defaultdict(list)
for h in H:
    by3[h[:3]].append(h)
assert len(H) == 1512 and all(map(even, H)) and {len(v) for v in by3.values()} == {3}
assert min(sum(x != i for i, x in enumerate(h)) for h in H[1:]) == 6

# Fix the first 16-n letters. On the other n letters the first m=n-9
# inputs are markers. Develop seed p by all h p k, with left-to-right
# products, H acting only on the last nine inputs, and k in target group K.
def experiment(n, K, name, budget=35):
    t0 = monotonic()
    m = n - 9
    I = tuple(range(n))
    assert all(map(even, K))
    normalize, bases = {}, []
    for base in permutations(I, m):
        if base in normalize:
            continue
        bases.append(base)
        for k in K:
            prefix = tuple(k[x] for x in base)
            assert prefix not in normalize  # K acts freely on marker tuples
            inv = tuple(k.index(i) for i in I)
            normalize[prefix] = (base, inv)
    first3 = {base: tuple(v for v in I if v not in base)[:3] for base in bases}
    def canonical(p):
        base, k = normalize[p[:m]]
        tail = tuple(k[x] for x in p[m:])
        triple = tuple(tail.index(x) for x in first3[base])
        return base + min(tuple(tail[i] for i in h) for h in by3[triple])

    parts = []
    for base in bases:
        head = base + first3[base]
        rest = [i for i in I if i not in head]
        part = sorted({canonical(head + tail) for tail in permutations(rest) if even(head + tail)})
        assert len(part) == 120
        parts.append(part)
    verts = sum(parts, [])
    index = {p: i for i, p in enumerate(verts)}

    bad = []
    for a, b, c in combinations(I, 3):
        if a >= m:
            continue
        for b1, c1 in ((b, c), (c, b)):
            r = list(I)
            r[a], r[b1], r[c1] = b1, c1, a
            bad.append(tuple(r))
    for a, b, c, d in combinations(I, 4):
        if a >= m:
            continue
        for u, v, w in ((b, c, d), (c, b, d), (d, b, c)):
            r = list(I)
            r[a], r[u], r[v], r[w] = u, a, w, v
            bad.append(tuple(r))
    assert len(set(bad)) == 2*(comb(n,3)-comb(9,3)) + 3*(comb(n,4)-comb(9,4))

    # Every center orbit has size |H||K|. For each orbit and each
    # forbidden source difference meeting a marker, mark the orbit hit.
    # Differences missing the markers cannot conflict: K is marker-free
    # and distinct elements of H differ on at least six inputs.
    masks = [((1 << 120)-1) << (120*j) for j in range(len(parts))]
    full = (1 << len(verts))-1
    adj, valid = [], 0
    for i, p in enumerate(verts):
        hit = {index[canonical(tuple(p[j] for j in r))] for r in bad}
        if i not in hit:
            valid |= 1 << i
        adj.append((full ^ masks[i//120]) & ~sum(1 << j for j in hit))
    allowed = [mask & valid for mask in masks]
    edges = Counter()
    for i in range(len(parts)):
        for j in range(i):
            edges[sum((adj[v] & allowed[j]).bit_count() for v in range(120*i, 120*i+120)
                      if valid >> v & 1)] += 1
    print(name, "n, |K|, parts, bad differences:", (n,len(K),len(parts),len(bad)),
          "self-compatible per part:", [a.bit_count() for a in allowed],
          "bipartite edge-count histogram:", sorted(edges.items()), flush=True)

    nodes = 0
    stop = monotonic() + budget
    def dfs(left, avail, chosen):
        nonlocal nodes
        nodes += 1
        if nodes % 2048 == 0 and monotonic() > stop:
            raise TimeoutError
        if not left:
            return chosen
        j = min(left, key=lambda a: (allowed[a] & avail).bit_count())
        opts = allowed[j] & avail
        rest = [a for a in left if a != j]
        while opts:
            bit = opts & -opts
            v = bit.bit_length()-1
            sol = dfs(rest, avail & adj[v], chosen + [v])
            if sol is not None:
                return sol
            opts ^= bit
        return None
    try:
        sol = dfs(list(range(len(parts))), valid, [])
    except TimeoutError:
        print(name, "DFS incomplete:", nodes, "nodes", flush=True)
        return False
    if sol is None:
        print(name, "NO clique, exhaustive DFS nodes:", nodes, flush=True)
        return False
    reps = sorted(verts[i] for i in sol)
    # Independent product test: canonicalize each t p, not its differences.
    # H,K act freely on odd permutations too, so counting odd orbits is exact.
    odd = []
    for p in reps:
        for a,b in combinations(I,2):
            q = list(p)
            q[a],q[b] = q[b],q[a]
            odd.append(canonical(tuple(q)))
    assert len(set(odd)) == len(reps)*comb(n,2)
    centers = len(reps)*len(H)*len(K)
    print(name, "CLIQUE seeds:", reps, "nodes:", nodes,
          "center count:", centers, "distinct internal products:", len(set(odd))*len(H)*len(K),
          "distinct S16 products:", 120*centers, "seconds:", round(monotonic()-t0,2), flush=True)
    return True

# Three varying markers: PSL(2,11) on F11 U {infinity=11}.
K12 = closure(12, [
    tuple((x+1)%11 for x in range(11)) + (11,),
    (11,) + tuple((-pow(x,-1,11))%11 for x in range(1,11)) + (0,),
])
assert len(K12) == 660
experiment(12, K12, "three markers, PSL(2,11)")

# Two varying markers: even affine maps x -> a*x+b on F11.
tr = tuple((x+1)%11 for x in range(11))
K11 = closure(11, [tr, tuple((3*x)%11 for x in range(11))])
assert len(K11) == 55
if not experiment(11, K11, "two markers, even affine"):
    experiment(11, closure(11, [tr]), "two markers, translations")
```
