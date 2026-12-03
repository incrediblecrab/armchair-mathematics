```python
from collections import Counter

LIMIT = 20
base = (1, 0, 0)  # all coordinates are doubled

def act(s, p):
    a, b, c = p
    return ((2-a, b, c), (b, a, c), (a, c, b), (a, b, -c))[s]

def bits(mask):
    while mask:
        b = mask & -mask
        yield b.bit_length() - 1
        mask ^= b

# BFS gives a reduced word for the minimal lift of each coset.
P, word, rank, parent = [base], [""], [0], [None]
index = {base: 0}
for u, p in enumerate(P):
    if rank[u] == LIMIT:
        continue
    for s in range(4):
        q = act(s, p)
        if q not in index:
            index[q] = len(P)
            P.append(q)
            word.append(str(s) + word[u])
            rank.append(rank[u] + 1)
            parent.append((s, u))

N = len(P)
odd = [next(i for i in range(3) if p[i] % 2) for p in P]
assert all(sum(a % 2 for a in p) == 1 for p in P)

# For w = s v, prepend s or skip it in every projected subword of v.
ideal, above = [1], [0] * N
for s, v in parent[1:]:
    mask = ideal[v]
    for u in bits(ideal[v]):
        mask |= 1 << index[act(s, P[u])]
    ideal.append(mask)
for w, I in enumerate(ideal):
    for x in bits(I ^ (1 << w)):
        assert rank[x] < rank[w]
        above[x] |= 1 << w

adj, hidden = [0] * N, [0] * N
# Three mirror families relative to the start: axis, diagonal preserving
# the odd-coordinate position, diagonal moving the odd-coordinate position.
family = [[0] * N for _ in range(3)]
for u, p in enumerate(P):
    for v in range(u):
        q = P[v]
        D = [i for i in range(3) if p[i] != q[i]]
        if len(D) == 1:
            i, = D
            edge = (p[i] + q[i]) % 2 == 0
            f = 0
        elif len(D) == 2:
            i, j = D
            a, b = q[i]-p[i], q[j]-p[j]
            if abs(a) != abs(b):
                continue
            sign = 1 if a == b else -1
            edge = (p[i]+q[i] + sign*(p[j]+q[j])) % 4 == 0
            f = 1 if odd[u] == odd[v] else 2
            if a % 2 == 0 and odd[u] in D:
                assert not edge and odd[u] == odd[v]
                hidden[u] |= 1 << v
                hidden[v] |= 1 << u
        else:
            continue
        if edge:
            assert rank[v] < rank[u] and (ideal[u] >> v) & 1
            adj[u] |= 1 << v
            adj[v] |= 1 << u
            family[f][u] |= 1 << v
            family[f][v] |= 1 << u

# Independent completeness check by applying the mirrors themselves.
# For endpoints in [-B,B]^3, 2m is a sum/difference of two endpoint
# coordinates, so |m| <= B suffices for both sorts of mirrors.
B = max(abs(a) for p in P for a in p)
for u, p in enumerate(P):
    images = set()
    for m in range(-B, B+1):
        for i in range(3):
            q = list(p)
            q[i] = 2*m - p[i]
            images.add(tuple(q))
            for j in range(i):
                for sign in (-1, 1):
                    q = list(p)
                    q[i], q[j] = 2*m-sign*p[j], sign*(2*m-p[i])
                    images.add(tuple(q))
    images.discard(p)
    assert {index[q] for q in images if q in index} == set(bits(adj[u]))
    assert (adj[u] & ideal[u]).bit_count() == rank[u]

rows = [Counter() for _ in range(LIMIT+1)]
detector_counts, family_masks, odd_masks = Counter(), Counter(), Counter()
odd_classes = [sum(1 << u for u in range(N) if odd[u] == i) for i in range(3)]
best_hidden = best_general = None
for w, I in enumerate(ideal):
    L = rank[w]
    C = rows[L]
    C["tops"] += 1
    C["top_point_pairs"] += I.bit_count()
    positive = 0
    for u in bits(I):
        d = (adj[u] & I).bit_count()
        assert d >= L
        if d > L:
            positive |= 1 << u
    C["positive_pairs"] += positive.bit_count()
    C["positive_tops"] += bool(positive)
    for x in bits(I):
        up = above[x] & positive
        H = up & hidden[x]
        C["hidden_positive_triples_any_start"] += H.bit_count()
        if not up or (positive >> x) & 1:
            continue
        C["zero_starts_with_positive_above"] += 1
        det = adj[x] & up
        n = det.bit_count()
        C["all_lookup_failures"] += not det
        z = next(bits(up))
        key = (n, L, w, x, z)
        if best_general is None or key < best_general:
            best_general = key
        if H:
            C["hidden_positive_triples_zero_start"] += H.bit_count()
            C["zero_starts_with_hidden_positive"] += 1
            C["hidden_lookup_failures"] += not det
            detector_counts[n] += 1
            family_masks[tuple(i for i in range(3) if det & family[i][x])] += 1
            odd_masks[tuple(i+1 for i in range(3) if det & odd_classes[i])] += 1
            z = next(bits(H))
            key = (n, L, w, x, z)
            if best_hidden is None or key < best_hidden:
                best_hidden = key

fields = ("tops", "top_point_pairs", "positive_tops", "positive_pairs",
          "zero_starts_with_positive_above", "hidden_positive_triples_any_start",
          "hidden_positive_triples_zero_start", "zero_starts_with_hidden_positive",
          "hidden_lookup_failures", "all_lookup_failures")
total = sum(rows, Counter())
print("TOTAL", {k: total[k] for k in fields})
print("L : tops, zero starts with positive above, hidden triples from zero,"
      " zero starts with hidden positive, hidden failures")
for L, C in enumerate(rows):
    print(L, *(C[fields[i]] for i in (0, 4, 6, 7, 8)))
print("Among zero starts with hidden positives:")
print("number of positive upward neighbors -> starts:", sorted(detector_counts.items()))
print("detector families (0=axis,1=preserving diagonal,2=moving diagonal) -> starts:",
      sorted(family_masks.items()))
print("odd-coordinate positions of detectors (1-based) -> starts:", sorted(odd_masks.items()))

def embedding(W, target):
    paths = {base: ()}
    for i in reversed(range(len(W))):
        for p, path in list(paths.items()):
            q = act(int(W[i]), p)
            cand = (i+1,) + path
            if q not in paths or (len(cand), cand) < (len(paths[q]), paths[q]):
                paths[q] = cand
    ans = paths[P[target]]
    assert len(ans) == rank[target]
    return ans

def certificate(key):
    n, L, w, x, z = key
    I = ideal[w]
    degree = lambda u: (adj[u] & I).bit_count()
    zw = embedding(word[w], z)
    zword = "".join(word[w][i-1] for i in zw)
    xz = embedding(zword, x)
    xword = "".join(zword[i-1] for i in xz)
    print("example: positive detectors =", n, "; proposed hidden diagonal =", bool(hidden[x] & (1 << z)))
    for label, u, W in (("x", x, xword), ("z", z, zword), ("w", w, word[w])):
        print(label, "doubled point", P[u], "quotient length, degree", rank[u], degree(u),
              "maximal lift", W + "02323", "ordinary length, degree", rank[u]+5, degree(u)+5)
    print("1-based z positions in w:", zw, "; x positions in that z word:", xz)
    print("complete upward coset star: (doubled point, quotient length, quotient degree)")
    print([(P[u], rank[u], degree(u)) for u in bits(adj[x] & above[x] & I)])

if best_hidden is not None:
    certificate(best_hidden)
if best_general is not None and (best_hidden is None or best_general[0] < best_hidden[0]):
    certificate(best_general)
```
