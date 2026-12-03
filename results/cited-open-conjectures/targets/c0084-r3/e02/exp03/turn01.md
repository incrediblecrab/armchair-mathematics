```python
from collections import Counter

R = 14
A = ((2, -3, 0), (-1, 2, -2), (0, -1, 2))
S = "abc"
E = tuple(int(i == j) for j in range(3) for i in range(3))

def right(M, s):
    # Column j is the image of alpha_j.
    return tuple(M[3*j+i] - A[s][j]*M[3*s+i]
                 for j in range(3) for i in range(3))

def members(bits):
    while bits:
        b = bits & -bits
        yield b.bit_length() - 1
        bits ^= b

def names(mask):
    return "".join(S[s] for s in range(3) if mask & (1 << s)) or "-"

mat, word, length, parent = [E], [""], [0], [None]
index, step, desc = {E: 0}, [], []
layers = [[] for _ in range(R + 1)]
for v, M in enumerate(mat):
    h = length[v]
    layers[h].append(v)
    row, D = [], 0
    for s in range(3):
        N = right(M, s)
        if N not in index and h < R:
            index[N] = len(mat)
            mat.append(N)
            word.append(word[v] + S[s])
            length.append(h + 1)
            parent.append((v, s))
        u = index.get(N, -1)
        row.append(u)
        col = M[3*s:3*s+3]
        neg = max(col) <= 0
        assert any(col) and (neg or min(col) >= 0)
        assert neg == (u >= 0 and length[u] < h)
        D |= int(neg) << s
    step.append(row)
    desc.append(D)
assert 7 not in desc
print("sphere sizes, lengths 0..14:", [len(layer) for layer in layers])

n = len(mat)
down, covers, ideal, up = [], [], [], [0]*n
for v in range(n):
    if v:
        p, s = parent[v]
        # Position-ordered deletion products of word[p]+s, without reducing
        # the list to covers. The transition table evaluates each product.
        ds = [step[u][s] for u in down[p]] + [p]
    else:
        ds = []
    assert len(set(ds)) == length[v]
    assert all(0 <= u < v and (length[v]-length[u]) % 2 for u in ds)
    down.append(ds)
    cs = [u for u in ds if length[u]+1 == length[v]]
    covers.append(cs)
    B = 1 << v
    for u in cs:
        B |= ideal[u]
    ideal.append(B)
    for u in ds:
        up[u] |= 1 << v
    if v:
        # Independent Bruhat subword check of the entire cover-built ideal.
        B2 = ideal[p]
        for u in members(ideal[p]):
            B2 |= 1 << step[u][s]
        assert B2 == B

def certificate(x, w, z, C, degree):
    def item(y):
        return (word[y] or "e", length[y], degree[y], names(desc[y]))
    def edge(y):
        return (item(y), down[y].index(x)+1)  # delete this position to get x
    U = list(members(up[x] & ideal[w]))
    assert (ideal[w] >> z) & 1 and (ideal[z] >> x) & 1
    return dict(C=names(C), x=item(x), w=item(w), witness=item(z),
                number_up=len(U),
                eligible_up=[edge(y) for y in U if desc[y] & C == C],
                positive_up=[edge(y) for y in U if degree[y] > length[w]])

pairs, zero, need, failed = Counter(), Counter(), Counter(), Counter()
ab_profiles, ab_edges = Counter(), Counter()
first_failure, ab_examples = {}, {}
ordinary_misses = 0

for h, layer in enumerate(layers):
    for w in layer:
        B = ideal[w]
        V = list(members(B))
        degree = {u: length[u] + (up[u] & B).bit_count() for u in V}
        assert min(degree.values()) >= h and degree[w] == h
        for s in members(desc[w]):
            assert all(degree[step[u][s]] == degree[u] for u in V)
        positive = sum(1 << u for u in V if degree[u] > h)
        witness = {u: u for u in members(positive)}
        for v in reversed(V):
            if v in witness:
                for u in covers[v]:
                    witness.setdefault(u, witness[v])
        for x in V:
            C = desc[x] & desc[w]
            pairs[C] += 1
            if degree[x] != h:
                continue
            zero[C] += 1
            if x not in witness:
                continue
            need[C] += 1
            P = list(members(up[x] & positive))
            retained = tuple(sorted({desc[y] & C for y in P}))
            ordinary_misses += int(not P)
            if C == 3:
                ab_profiles[retained] += 1
                ab_edges.update(desc[y] & C for y in P)
                if retained not in ab_examples:
                    ab_examples[retained] = certificate(x, w, witness[x], C, degree)
            if C not in retained:
                failed[C] += 1
                if C not in first_failure:
                    first_failure[C] = certificate(x, w, witness[x], C, degree)
    if h in (10, 12, 14):
        print("cumulative radius", h, "tops", sum(map(len, layers[:h+1])),
              "endpoint pairs", sum(pairs.values()), "zero-bottom", sum(zero.values()),
              "zero-bottom with positive witness", sum(need.values()),
              "no ordinary positive neighbor", ordinary_misses,
              "no C-eligible positive neighbor", sum(failed.values()))
        print("  C : (pairs, zero-bottom, needs detection, failures)",
              {names(c): (pairs[c], zero[c], need[c], failed[c]) for c in sorted(pairs)})
        print("  C=ab positive-neighbor retention profiles, counted by interval:",
              {tuple(names(m) for m in k): v for k, v in sorted(ab_profiles.items())})
        print("  C=ab positive edges by retained descents:",
              {names(m): ab_edges[m] for m in range(4)})
print("Certificate vertex format: (reduced word, length, full degree, right descents);",
      "edge adds 1-based deletion position in the upper word.")
print("First failure per shared descent set:", first_failure)
print("First ab example per retention profile:", ab_examples)
```
