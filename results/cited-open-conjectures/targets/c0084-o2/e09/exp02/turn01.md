```python
from collections import Counter, defaultdict

BOUND = 12
abc = "abc"
planes = ("P=aP", "bP", "cP")

# Basis (alpha_a, sqrt(3)*alpha_b, alpha_c). Matrices are tuples of columns.
E = ((1, 0, 0), (0, 1, 0), (0, 0, 1))
C = ((-2, 3, 1), (1, -2, 1), (1, 3, -2))

def right_mul(M, s):
    v = M[s]
    return tuple(tuple(col[i] + C[s][j] * v[i] for i in range(3))
                 for j, col in enumerate(M))

def plane_mask(root):
    p, q, r = root
    return int(q == r) | (int(p == q) << 1) | (int(r == p + 2*q) << 2)

# Exact BFS in the faithful geometric representation.
mat, word, parent, last = [E], [""], [-1], [-1]
ids, right = {E: 0}, []
for u, M in enumerate(mat):
    row = []
    if len(word[u]) < BOUND:
        for s in range(3):
            A = right_mul(M, s)
            v = ids.get(A)
            if v is None:
                v = ids[A] = len(mat)
                mat.append(A)
                word.append(word[u] + abc[s])
                parent.append(u)
                last.append(s)
            row.append(v)
    right.append(row)

length = list(map(len, word))
N = len(mat)
down = [[] for _ in mat]
up = [[] for _ in mat]
filtered = [[[] for _ in mat] for _ in planes]
for v in range(1, N):
    p, s = parent[v], last[v]
    # Delete one letter, retaining even nonreduced deletion products.
    # Appending s preserves the left label of each earlier deletion.
    down[v] = [(right[u][s], mask) for u, mask in down[p]]
    down[v].append((p, plane_mask(mat[p][s])))
    assert len({u for u, _ in down[v]}) == length[v]
    for u, mask in down[v]:
        assert length[u] < length[v]
        up[u].append(v)
        for h in range(3):
            if mask & (1 << h):
                filtered[h][v].append(u)

def interval(w):
    I = {0}
    for c in word[w]:
        s = abc.index(c)
        I |= {right[u][s] for u in I}
    return I

def name(u):
    return word[u] or "e"

tops = Counter()
sizes = [Counter() for _ in planes]
eligible_len = Counter()
forced_len = Counter()
forced_comp = Counter()
forced_ys = Counter()
zero_predecessors = Counter()
star_hist = Counter()
min_rise_source = None
best = None

for w in range(N):
    if len(set(word[w])) != 3:
        continue
    L = length[w]
    tops[L] += 1
    I = interval(w)
    # Each vertex contributes all its length-many downward reflection edges.
    degree = {u: length[u] for u in I}
    for v in I:
        for u, _ in down[v]:
            degree[u] += 1
    assert min(degree.values()) >= L and degree[w] == L

    stars = {}
    for h in range(3):
        adj = defaultdict(list)
        for v in I:
            for u in filtered[h][v]:
                adj[v].append(u)
                adj[u].append(v)
        sizes[h][1] += len(I) - len(adj)
        seen = set()
        for start in adj:
            if start in seen:
                continue
            seen.add(start)
            stack, component = [start], []
            while stack:
                v = stack.pop()
                component.append(v)
                for u in adj[v]:
                    if u not in seen:
                        seen.add(u)
                        stack.append(u)
            n = len(component)
            sizes[h][n] += 1
            if n < 7 or n % 2 == 0:
                continue
            eligible_len[L] += 1
            k = n // 2
            assert Counter(len(adj[u]) for u in component) == {k: k+1, k+1: k}
            any_forced = False
            for y in component:
                if len(adj[y]) != k:
                    continue
                zs = [z for z in adj[y] if length[z] > length[y]
                      and len(adj[z]) == k+1]
                if not zs:
                    continue
                z = min(zs, key=lambda u: (length[u], word[u]))
                rise = (degree[y]-L, L, name(w), planes[h], n,
                        name(y), name(z), degree[y], degree[z])
                if min_rise_source is None or rise < min_rise_source:
                    min_rise_source = rise
                if degree[y] != L:
                    continue
                assert all(degree[t] > L for t in zs)
                any_forced = True
                forced_ys[h] += 1
                for x, mask in down[y]:
                    if length[x]+1 != length[y] or mask & (1 << h) or degree[x] != L:
                        continue
                    if x not in stars:
                        stars[x] = sorted(v for v in up[x] if v in I)
                        assert len(stars[x]) + length[x] == degree[x]
                    hits = sum(degree[v] > L for v in stars[x])
                    zero_predecessors[h] += 1
                    star_hist[hits] += 1
                    key = (hits, L, len(I), w, h, x, y, z, n)
                    if best is None or key < best:
                        best = key
            if any_forced:
                forced_comp[h] += 1
                forced_len[L] += 1

print("full-support tops by length:", dict(sorted(tops.items())), "total", sum(tops.values()))
for h, label in enumerate(planes):
    print(label, "odd component size:count",
          {n: sizes[h][n] for n in sorted(sizes[h]) if n % 2},
          "odd >=7", sum(c for n,c in sizes[h].items() if n >= 7 and n % 2),
          "forced components", forced_comp[h], "forced (component,y)", forced_ys[h],
          "eligible zero (component,y,x)", zero_predecessors[h])
print("by length (odd >=7, forced):",
      {L: (eligible_len[L], forced_len[L]) for L in sorted(tops)})
print("positive full upward neighbors:frequency over eligible (w,plane,y,x)",
      dict(sorted(star_hist.items())))
print("minimum source defect on an eligible slice rise "
      "(q_y,L,w,plane,size,y,z,d_y,d_z):", min_rise_source)

if best is None:
    print("minimum at a zero predecessor: undefined (empty set)")
else:
    hits, L, _, w, h, x, y, z, n = best
    I = interval(w)

    # Independent star and degree certificate: odd parity and (v*u^-1)^2=e.
    def product(A, B):
        return tuple(tuple(sum(A[k][i]*b[k] for k in range(3)) for i in range(3))
                     for b in B)

    def reflection_neighbors(u):
        inv = E
        for c in reversed(word[u]):
            inv = right_mul(inv, abc.index(c))
        assert product(mat[u], inv) == E
        out = set()
        for v in I:
            if (length[v]-length[u]) % 2:
                t = product(mat[v], inv)
                if product(t, t) == E:
                    out.add(v)
        assert out == ({v for v in up[u] if v in I} | {v for v, _ in down[u]})
        return out

    Nx = reflection_neighbors(x)
    star = sorted((v for v in Nx if length[v] > length[x]), key=lambda v: (length[v], word[v]))
    degrees = {u: len(reflection_neighbors(u)) for u in set(star) | {y, z}}
    assert y in star and z in reflection_neighbors(y) and length[z] > length[y]
    assert len(Nx) == degrees[y] == L < degrees[z]
    assert sum(degrees[v] > L for v in star) == hits
    print("minimum", hits, "w", name(w), "interval size", len(I),
          "plane", planes[h], "slice size", n, "x,y,z", (name(x), name(y), name(z)),
          "degrees", (len(Nx), degrees[y], degrees[z]))
    print("entire upward star of x (word,degree):", [(name(v), degrees[v]) for v in star])
```
