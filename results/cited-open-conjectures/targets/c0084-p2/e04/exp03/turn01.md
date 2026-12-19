```python
from collections import Counter

A = ((2, -1, -1), (-1, 2, -1), (-2, -2, 2))
E = (1, 0, 0, 0, 1, 0, 0, 0, 1)
LIMIT = 16
C = 4  # descent-mask bit for c

def right_matrix(m, s):
    # s(alpha_j) = alpha_j - A[s][j] alpha_s.
    return tuple(m[i+j] - m[i+s]*A[s][j]
                 for i in (0, 3, 6) for j in range(3))

def members(mask):
    while mask:
        b = mask & -mask
        yield b.bit_length() - 1
        mask ^= b

def word(h):
    return "".join("abc"[s] for s in words[h]) or "e"

# BFS in the faithful integral representation gives one reduced word per element.
mat, words, parent = [E], [()], [-1]
index = {E: 0}
for h, m in enumerate(mat):
    if len(words[h]) == LIMIT:
        break
    for s in range(3):
        n = right_matrix(m, s)
        if n not in index:
            index[n] = len(mat)
            mat.append(n)
            words.append(words[h] + (s,))
            parent.append(h)

N = len(mat)
length = list(map(len, words))
R = [tuple(index.get(right_matrix(m, s), -1) for s in range(3)) for m in mat]
bit = [1 << h for h in range(N)]
D = []
for h, m in enumerate(mat):
    desc = 0
    for s, v in enumerate(R[h]):
        col = m[s::3]
        assert any(col) and (min(col) >= 0 or max(col) <= 0)
        negative = max(col) <= 0
        assert negative == (v >= 0 and length[v] < length[h])
        if v >= 0:
            assert R[v][s] == h and abs(length[v]-length[h]) == 1
        desc |= int(negative) << s
    D.append(desc)
cmax = sum(bit[h] for h in range(N) if D[h] & C)

# down[h][i] is the product after deleting position i, with NO reducedness test.
# Strong exchange makes this the full list, not just the list of lower covers.
down, up, ideal = [()] * N, [0] * N, [1] + [0] * (N-1)
for h in range(1, N):
    p, s = parent[h], words[h][-1]
    down[h] = tuple(R[v][s] for v in down[p]) + (p,)
    assert len(set(down[h])) == length[h]
    ih = bit[h]
    for v in down[h]:
        assert v >= 0 and length[v] < length[h] and (length[h]-length[v]) % 2
        up[v] |= bit[h]
        if length[v]+1 == length[h]:
            ih |= ideal[v]
    ideal[h] = ih

def evaluate(text):
    h = 0
    for s in text:
        h = R[h]["abc".index(s)]
        assert h >= 0
    return h

dihedrals = bit[evaluate("acac")] | bit[evaluate("bcbc")]
assert dihedrals.bit_count() == 2

def certificate(w, x, deg, positive, even, odd):
    adj = up[x] & ideal[w]
    if even:
        y = next(members(even))
        z = R[y][2]
        assert length[z] == length[y]+1
    else:
        y = next(v for v in members(positive) if ideal[v] & bit[x])
        z = y if D[y] & C else R[y][2]
    assert ideal[z] & bit[x] and D[z] & C and deg[z] == deg[y] > length[w]

    def entry(v):
        return (word(v), length[v], deg[v])
    return {
        "w (word,length,degree)": entry(w),
        "interval_size": len(deg),
        "x (word,length,degree)": entry(x),
        "D_R(w),D_R(x)": tuple("".join("abc"[s] for s in range(3) if D[v] & (1<<s))
                                 for v in (w, x)),
        "positive_y,coset_max_z": (entry(y), entry(z)),
        "positive_even,positive_odd": (even.bit_count(), odd.bit_count()),
        "ALL_upward_neighbors (word,length,degree,c_descent,1-based_deletion_giving_x)":
            [(*entry(v), bool(D[v] & C), down[v].index(x)+1) for v in members(adj)]
    }

stats, tops_by_length, hist = Counter(), Counter(), Counter()
candidate = near = near_key = None
for w in range(N):
    if not D[w] & C:
        continue
    iw = ideal[w]
    if iw & dihedrals != dihedrals:
        continue
    # Independently reconstruct this full interval by subwords of the BFS word.
    vertices = {0}
    for s in words[w]:
        vertices |= {R[v][s] for v in vertices}
    assert -1 not in vertices and sum(bit[v] for v in vertices) == iw
    L = length[w]
    tops_by_length[L] += 1
    deg = {v: length[v] + (up[v] & iw).bit_count() for v in vertices}
    assert min(deg.values()) == L and deg[w] == L
    assert all(R[v][2] in deg and deg[R[v][2]] == deg[v] for v in vertices)

    positive = below_positive = 0
    for v, d in deg.items():
        if d > L:
            positive |= bit[v]
            below_positive |= ideal[v]
    for x in sorted(vertices):
        if D[x] & D[w] != C:
            continue
        stats["descent_filtered_pairs"] += 1
        if deg[x] != L:
            continue
        stats["zero_defect_pairs"] += 1
        if not below_positive & bit[x]:
            continue
        stats["zero_with_positivity_above"] += 1
        posadj = up[x] & positive
        odd = posadj & cmax
        even = posadj ^ odd
        if posadj:
            stats["with_any_positive_neighbor"] += 1
        if even:
            stats["with_positive_even_gap_coset"] += 1
            hist[odd.bit_count()] += 1
        if not odd:
            stats["counterexamples"] += 1
            if candidate is None:
                candidate = certificate(w, x, deg, positive, even, odd)
        elif even:
            key = (odd.bit_count(), L, -even.bit_count(), length[x], w, x)
            if near_key is None or key < near_key:
                near_key = key
                near = certificate(w, x, deg, positive, even, odd)

print("Ball size and sphere sizes:", N, sorted(Counter(length).items()))
print("Filtered tops (all, no symmetry reduction):", sum(tops_by_length.values()),
      sorted(tops_by_length.items()))
print("Pair counts:", dict(stats), "counterexamples:", stats["counterexamples"])
print("Odd-gap positive coset counts conditional on at least one even-gap positive:",
      sorted((hist | Counter()).items()), "zero bin:", hist[0])
print("Counterexample:" if candidate is not None else "Closest observed pair:",
      candidate if candidate is not None else near)
```
