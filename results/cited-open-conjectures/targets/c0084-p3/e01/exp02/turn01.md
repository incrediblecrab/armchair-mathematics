```python
from collections import Counter

def right(u, s):
    a, b, c = u
    return ((c - 3, b, a + 3), (b, a, c), (a, c, b))[s]

def window_length(u):
    return sum(abs((u[j] - u[i]) // 3) for j in range(3) for i in range(j))

def bits(mask):
    while mask:
        b = mask & -mask
        yield b.bit_length() - 1
        mask ^= b

e = (1, 2, 3)
win, word, parent, index = [e], [()], [-1], {e: 0}
for i, u in enumerate(win):
    if len(word[i]) == 30:
        continue
    for s in range(3):
        v = right(u, s)
        if v not in index:
            index[v] = len(win)
            win.append(v)
            word.append(word[i] + (s,))
            parent.append(i)

n = len(win)
L = list(map(len, word))
assert n == 1396 and all(window_length(u) == L[i] for i, u in enumerate(win))
assert Counter(L) == {0: 1, **{k: 3*k for k in range(1, 31)}}
marked = sum(1 << i for i, u in enumerate(win) if u[0] > u[1])

# I[v] is computed by the subword recurrence. up[x] uses all deletions,
# including deletions producing nonreduced words.
I, up = [1] + [0]*(n-1), [0]*n
for v in range(1, n):
    r = word[v]
    P = I[parent[v]]
    m = P
    for j in bits(P):
        m |= 1 << index[right(win[j], r[-1])]
    I[v] = m

    down = set()
    for k in range(len(r)):
        u = e
        for s in r[:k] + r[k+1:]:
            u = right(u, s)
        down.add(index[u])
    assert len(down) == L[v]
    covers_ideal = 1 << v
    for j in down:
        assert L[j] < L[v] and (m >> j) & 1
        up[j] |= 1 << v
        if L[j] == L[v] - 1:
            covers_ideal |= I[j]
    assert covers_ideal == m

rows = [Counter() for _ in range(31)]
bad_example = ordinary_example = None
for w in bits(marked):
    m, h = I[w], L[w]
    row = rows[h]
    row["tops"] += 1
    pos = below_pos = 0
    for z in bits(m):
        d = L[z] + (up[z] & m).bit_count()
        assert d >= h
        if d > h:
            pos |= 1 << z
            below_pos |= I[z]

    mx = m & marked
    row["pairs"] += mx.bit_count()
    row["positive_at_x"] += (mx & pos).bit_count()
    for x in bits(mx & below_pos & ~pos):
        row["zero_with_positive_above"] += 1
        positive_neighbors = up[x] & pos
        eligible = positive_neighbors & marked
        if not positive_neighbors:
            row["no_ordinary_witness"] += 1
        key = (h, (up[x] & m).bit_count(), word[w], word[x])
        if not eligible:
            row["counterexamples"] += 1
            if bad_example is None or key < bad_example[0]:
                bad_example = (key, w, x)
        elif ordinary_example is None or key < ordinary_example[0]:
            ordinary_example = (key, w, x)

cols = ("tops", "pairs", "positive_at_x", "zero_with_positive_above",
        "no_ordinary_witness", "counterexamples")
print("ball", n, "columns:", *cols)
total = sum(rows, Counter())
print("TOTAL", *(total[c] for c in cols))
for h in range(1, 31):
    print(h, *(rows[h][c] for c in cols))

# Independently recover the chosen interval's edges by left affine
# transpositions. The increasing changed entry fixes the label t_{a,b}.
def left_label(u, v):
    changed = [i for i in range(3) if u[i] != v[i]]
    if len(changed) != 2:
        return None
    i, j = changed
    if u[i] > v[i]:
        i, j = j, i
    delta = v[i] - u[i]
    if delta <= 0 or u[j] - v[j] != delta or (v[i] - u[j]) % 3 or delta % 3 == 0:
        return None
    a = 1 + (u[i] - 1) % 3
    return a, a + delta

sample = bad_example or ordinary_example
if sample:
    _, w, x = sample
    verts = list(bits(I[w]))
    def neighbors(j):
        return [k for k in verts if left_label(win[j], win[k]) is not None]
    def desc(j):
        return win[j][0] > win[j][1]
    def name(j):
        return ''.join(map(str, word[j])) or 'e'
    deg = {j: len(neighbors(j)) for j in verts}
    assert all(deg[j] == L[j] + (up[j] & I[w]).bit_count() for j in verts)
    print("COUNTEREXAMPLE" if bad_example else "NON-COUNTEREXAMPLE illustrating lookup")
    print("w, window, length, marked, interval size:", name(w), win[w], L[w], desc(w), len(verts))
    print("x, window, length, marked, degree:", name(x), win[x], L[x], desc(x), deg[x])
    print("ALL upward neighbors of x: word, window, left label (a,b), length, degree, marked")
    ux = [j for j in neighbors(x) if L[j] > L[x]]
    for j in ux:
        print(name(j), win[j], left_label(win[x], win[j]), L[j], deg[j], desc(j))
    z = next((j for j in ux if deg[j] > L[w]), None)
    if z is None:
        z = next(j for j in verts if (I[j] >> x) & 1 and deg[j] > L[w])
    print("positive witness: word, window, length, degree, defect:",
          name(z), win[z], L[z], deg[z], deg[z] - L[w])
    print("ALL upward labels at witness:",
          [left_label(win[z], win[j]) for j in neighbors(z) if L[j] > L[z]])
```
