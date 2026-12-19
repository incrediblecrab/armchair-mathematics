```python
from collections import Counter, defaultdict

BOUND = 16
e = (1, 2, 3, 4)

def step(v, s):
    a, b, c, d = v
    return ((d-4, b, c, a+4), (b, a, c, d),
            (a, c, b, d), (a, b, d, c))[s]

W, word, parent, index = [e], [()], [None], {e: 0}
for i, v in enumerate(W):
    if len(word[i]) == BOUND:
        continue
    for s in range(4):
        u = step(v, s)
        if u not in index:
            index[u] = len(W)
            W.append(u)
            word.append(word[i] + (s,))
            parent.append((i, s))

N = len(W)
L = list(map(len, word))
R = [[index.get(step(v, s), -1) for s in range(4)] for v in W]
bit = [1 << i for i in range(N)]
for v, l in zip(W, L):
    assert l == sum(abs((v[j]-v[i]) // 4) for j in range(4) for i in range(j))

# For a reduced word P s, its subwords are subwords of P with s skipped
# or taken. Its one-deletion products are P and (one deletion of P) s.
ideal, lower, down, up = [(0,)], [1], [()], [0]*N
for v in range(1, N):
    p, s = parent[v]
    I = tuple(sorted(set(ideal[p]).union(R[u][s] for u in ideal[p])))
    assert I[0] == 0 and I[-1] == v
    ideal.append(I)
    lower.append(sum(bit[u] for u in I))
    ds = (p,) + tuple(R[u][s] for u in down[p])
    assert len(set(ds)) == L[v] and all(0 <= u < v and L[u] < L[v] for u in ds)
    down.append(ds)
    for u in ds:
        up[u] |= bit[v]

maxrep = [a > b and c > d for a, b, c, d in W]
Jmask = sum(bit[v] for v in range(N) if maxrep[v])
# Right H acts only on positions 1 and 3, by swapping them and by
# opposite shifts of 4. Thus positions 2 and 4 identify its cosets.
key = [(v[1], v[3]) for v in W]
stats = Counter()
by_length = defaultdict(Counter)
best = {}
seeds = {}
for n in range(-2, 3):
    a, b, c, d = 1-4*n, 2, 3+4*n, 4
    seeds[(max(a,b), min(a,b), max(c,d), min(c,d))] = n

def record(kind, score, w, x):
    if kind not in best or score < best[kind][0]:
        best[kind] = (score, w, x)

for w in range(N):
    if not maxrep[w]:
        continue
    I, mask, l = ideal[w], lower[w], L[w]
    deg = {v: L[v] + (up[v] & mask).bit_count() for v in I}
    assert min(deg.values()) == l
    assert sum(deg.values()) == 2*sum(L[v] for v in I)
    positive = sum(bit[v] for v in I if deg[v] > l)
    below_positive = 0
    slices = defaultdict(int)
    for v in I:
        slices[key[v]] |= bit[v]
        if deg[v] > l:
            below_positive |= lower[v]
    row = Counter(tops=1)
    for x in I:
        if not maxrep[x]:
            continue
        row["pairs"] += 1
        if deg[x] != l:
            continue
        row["zero_x"] += 1
        sl = slices[key[x]]
        size = sl.bit_count()
        # A nontrivial principal infinite-dihedral ideal has even size;
        # an ideal with both rank-k maxima has size 2k+1, k >= 1.
        two = size > 1 and size % 2 == 1
        row["zero_x_two_max"] += int(two)
        if not (below_positive & bit[x]):
            continue
        row["zero_x_positive_above"] += 1
        row["such_pairs_two_max"] += int(two)
        pos_up = up[x] & positive
        eligible_pos = pos_up & Jmask
        h_pos = pos_up & sl
        row["such_pairs_H_positive_neighbor"] += bool(h_pos)
        row["H_rise_but_no_eligible_H_rise"] += bool(h_pos and not (h_pos & Jmask))
        if not eligible_pos:
            row["hits"] += 1
        priority = (0 if h_pos and not (h_pos & Jmask) else
                    1 if h_pos else 2 if two else 3)
        score = (priority, l, eligible_pos.bit_count(), L[x], w, x)
        record("hit" if not eligible_pos else "near", score, w, x)
    by_length[l].update(row)
    stats.update(row)
    if W[w] in seeds:
        print("seed n, window, length, |I|, zero-x/positive-above pairs, hits:",
              seeds[W[w]], W[w], l, len(I), row["zero_x_positive_above"], row["hits"])

print("ball vertices:", N)
print("totals:", dict(stats), "hits:", stats["hits"])
print("length: (tops, pairs, zero-x/positive-above, H-rise, hits)")
for l, r in sorted(by_length.items()):
    print(l, tuple(r[k] for k in ("tops", "pairs", "zero_x_positive_above",
                                  "such_pairs_H_positive_neighbor", "hits")))

def members(mask):
    while mask:
        b = mask & -mask
        yield b.bit_length()-1
        mask ^= b

def embedding(u, v):
    positions = []
    for p in reversed(range(L[v])):
        a = R[u][word[v][p]]
        if a >= 0 and L[a] < L[u]:
            positions.append(p+1)
            u = a
    assert u == 0
    return positions[::-1]

def left_label(x, y):
    i = next(i for i in range(4) if W[x][i] != W[y][i])
    a, b = sorted((W[x][i], W[y][i]))
    k = (a-1)//4
    return (a-4*k, b-4*k)

for kind in ("hit", "near"):
    if kind not in best:
        continue
    _, w, x = best[kind]
    mask = lower[w]
    def degree(v):
        return L[v] + (up[v] & mask).bit_count()
    def data(v):
        return W[v], ''.join(map(str, word[v])), L[v], degree(v)
    above = [v for v in ideal[w] if lower[v] & bit[x] and degree(v) > L[w]]
    z = min(above, key=lambda v: (not maxrep[v], L[v], v))
    sl = sum(bit[v] for v in ideal[w] if key[v] == key[x])
    print(kind, "(window, reduced word, length, full degree)")
    print("w, x, z:", data(w), data(x), data(z), "|I_w|:", len(ideal[w]))
    print("1-based x in word(z), z in word(w):", embedding(x,z), embedding(z,w))
    print("H slice size and intrinsic maxima:", sl.bit_count(),
          [data(v) for v in members(sl) if not (up[v] & sl)])
    print("all eligible upward neighbors (left label, vertex):",
          [(left_label(x,y), data(y)) for y in members(up[x] & mask & Jmask)])
    print("all positive upward H-neighbors (left label, vertex):",
          [(left_label(x,y), data(y)) for y in members(up[x] & sl) if degree(y) > L[w]])
```
