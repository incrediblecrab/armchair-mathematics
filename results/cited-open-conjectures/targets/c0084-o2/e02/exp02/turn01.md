```python
from collections import Counter
from itertools import chain

N = 14
A = ((2, -1, 0), (-2, 2, -1), (0, -3, 2))
E = tuple(int(i == j) for i in range(3) for j in range(3))
S = [tuple(int(i == j) - (A[k][j] if i == k else 0)
           for i in range(3) for j in range(3)) for k in range(3)]

def mul(g, h):
    return tuple(g[i]*h[j] + g[i+1]*h[3+j] + g[i+2]*h[6+j]
                 for i in (0, 3, 6) for j in range(3))

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length() - 1
        m ^= b

# BFS gives one reduced word per distinct integral matrix.
mat, word, parent, last, right = [E], [""], [-1], [-1], []
idx = {E: 0}
for v, g in enumerate(mat):
    row = []
    if len(word[v]) < N:
        for s, h in enumerate(S):
            k = mul(g, h)
            u = idx.get(k)
            if u is None:
                u = idx[k] = len(mat)
                mat.append(k)
                word.append(word[v] + "abc"[s])
                parent.append(v)
                last.append(s)
            row.append(u)
    right.append(row)

n = len(mat)
L = list(map(len, word))
B = [1 << v for v in range(n)]
down = [0]*n
up = [0]*n
cover = [0]*n
ideal = [1] + [0]*(n-1)
for v in range(1, n):
    p, s = parent[v], last[v]
    # Delete one letter, retaining even the nonreduced products.
    for u in chain((p,), (right[h][s] for h in bits(down[p]))):
        assert L[u] < L[v] and not (down[v] & B[u])
        down[v] |= B[u]
        up[u] |= B[v]
        if L[u] + 1 == L[v]:
            cover[v] |= B[u]
    assert down[v].bit_count() == L[v]
    # Compute the ideal by subwords, independently checking by lower covers.
    m = ideal[p]
    for h in bits(ideal[p]):
        m |= B[right[h][s]]
    check = B[v]
    for h in bits(cover[v]):
        check |= ideal[h]
    assert m == check
    ideal[v] = m

def slice_partition(i, j, k, order):
    # D = k<i,j>k. Enumerate entire orbits before intersecting the ball:
    # an orbit path is not required to stay below the cutoff.
    gens = [mul(mul(S[k], S[t]), S[k]) for t in (i, j)]
    D, seen = [E], {E}
    for d in D:
        for h in gens:
            r = mul(d, h)
            if r not in seen:
                seen.add(r)
                D.append(r)
        assert len(D) <= order
    assert len(D) == order
    unseen = (1 << n) - 1
    out = []
    while unseen:
        v = (unseen & -unseen).bit_length() - 1
        parts = [0, 0]
        for d in D:
            u = idx.get(mul(d, mat[v]))
            if u is not None:
                assert unseen & B[u]
                parts[L[u] % 2] |= B[u]
        unseen ^= parts[0] | parts[1]
        # Verify the internal complete bipartite graph by strong exchange.
        for parity in (0, 1):
            for h in bits(parts[parity]):
                assert (up[h] | down[h]) & (parts[0] | parts[1]) == parts[1-parity]
        out.append(tuple(parts))
    return out

names = ("c<ab>c", "a<bc>a")
partitions = (slice_partition(0, 1, 2, 8), slice_partition(1, 2, 0, 12))
stages = ("0..12", "13", "14")
totals = {k: Counter() for k in stages}
rises = {(k, name): Counter() for k in stages for name in names}
examples = {}
witnesses = {}

def label(v):
    return word[v] or "e"

def certificate(w, x, z):
    m = ideal[w]
    def d(h):
        return L[h] + (up[h] & m).bit_count()
    return dict(w=label(w), length=L[w], interval_size=m.bit_count(),
                x=label(x), d_x=d(x), z=label(z), d_z=d(z),
                x_le_z=bool(ideal[z] & B[x]),
                all_upward_neighbors_of_x=[(label(h), d(h)) for h in bits(up[x] & m)])

for w, m in enumerate(ideal):
    stage = "0..12" if L[w] <= 12 else str(L[w])
    t = totals[stage]
    t["tops"] += 1
    t["vertices_with_multiplicity"] += m.bit_count()
    P = marked = closure = 0
    for v in bits(m):
        d = L[v] + (up[v] & m).bit_count()
        assert d >= L[w]
        if d > L[w]:
            P |= B[v]
            marked |= down[v]
            closure |= ideal[v]
    Z = m ^ P
    below = closure & Z
    missed = below & ~marked
    t["positive_vertices"] += P.bit_count()
    t["zero_below_positive"] += below.bit_count()
    t["lookup_failures"] += missed.bit_count()
    if missed and "full" not in witnesses:
        x = next(bits(missed))
        z = next(z for z in bits(P) if ideal[z] & B[x])
        witnesses["full"] = certificate(w, x, z)

    for name, partition in zip(names, partitions):
        c = rises[stage, name]
        for even, odd in partition:
            p, q = even & m, odd & m
            a, b = p.bit_count(), q.bit_count()
            if abs(a - b) != 1 or min(a, b) == 0:
                continue
            majority, minority = (p, q) if a > b else (q, p)
            for y in bits(majority & Z):
                zs = up[y] & minority
                if not zs:
                    continue
                assert not (zs & ~P)
                nz = zs.bit_count()
                xs = cover[y] & Z
                c["edges_with_zero_lower_cover" if xs else
                  "edges_without_zero_lower_cover"] += nz
                for x in bits(xs):
                    visible = up[x] & P
                    assert bool(visible) == bool(marked & B[x])
                    c["zero_cover_quadruples"] += nz
                    if not visible:
                        c["certifying_quadruples"] += nz
                        assert missed & B[x]
                    key = (name, "near_miss" if visible else "witness")
                    if key not in examples:
                        z = next(bits(zs))
                        ex = certificate(w, x, z)
                        ex.update(y=label(y), d_y=L[w],
                                  slice_degrees_y_z=(min(a, b), max(a, b)))
                        examples[key] = ex

print("Number of tops by exact length 0..14:", [L.count(i) for i in range(N+1)])
for k in stages:
    print("range", k, dict(totals[k]))
    for name in names:
        c = rises[k, name]
        print(name, {field: c[field] for field in
                     ("edges_with_zero_lower_cover", "edges_without_zero_lower_cover",
                      "zero_cover_quadruples", "certifying_quadruples")})
for key, ex in examples.items():
    print(key, ex)
print("Lookup counterexample certificates:", witnesses)
```
