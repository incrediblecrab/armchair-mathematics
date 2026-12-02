```python
from itertools import combinations

B = 14
e = (1, 2, 3, 4)

def step(h, s):
    a, b, c, d = h
    if s == 0:
        return (d - 4, b, c, a + 4)  # h(0) = d-4 and h(5) = a+4
    if s == 1:
        return (b, a, c, d)
    if s == 2:
        return (a, c, b, d)
    return (a, b, d, c)

def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit

def jdesc(h):
    a, b, c, d = h
    return tuple(s for s, test in ((0, d - 4 > a), (2, b > c)) if test)

H, word, parent, index = [e], [()], [-1], {e: 0}
for v, h in enumerate(H):
    assert sum(h) == 10 and len({a % 4 for a in h}) == 4
    assert len(word[v]) == sum(abs((h[j] - h[i]) // 4)
                               for i, j in combinations(range(4), 2))
    if len(word[v]) == B:
        continue
    for s in range(4):
        k = step(h, s)
        assert step(k, s) == h
        if k not in index:
            index[k] = len(H)
            H.append(k)
            word.append(word[v] + (s,))
            parent.append(v)

N = len(H)
L = list(map(len, word))
R = [[index.get(step(h, s), -1) for s in range(4)] for h in H]
D = [jdesc(h) for h in H]
M = sum(1 << v for v in range(N) if len(D[v]) == 2)
one = sum(1 << v for v in range(N) if len(D[v]) == 1)
I, up = [1] * N, [0] * N

for v in range(1, N):
    p, s = parent[v], word[v][-1]
    iw = I[p]
    for u in bits(I[p]):
        k = R[u][s]
        assert k >= 0
        iw |= 1 << k
    I[v] = iw

    down = set()
    for i in range(L[v]):
        u = 0
        for a in word[v][:i] + word[v][i + 1:]:
            u = R[u][a]
            assert u >= 0
        down.add(u)
    assert len(down) == L[v]
    for u in down:
        assert L[u] < L[v] and (iw >> u) & 1
        up[u] |= 1 << v

rows = [[0] * 9 for _ in range(B + 1)]
first_hit = first_parity = first_rise = None
for w in bits(M):
    iw, l = I[w], L[w]
    row = rows[l]
    row[0] += 1
    pos = below_pos = 0
    for z in bits(iw):
        d = L[z] + (up[z] & iw).bit_count()
        assert d >= l
        if d > l:
            pos |= 1 << z
            below_pos |= I[z]
    row[1] += bool(pos)

    for x in bits(iw & M):
        row[2] += 1
        if (pos >> x) & 1:
            continue
        row[3] += 1
        P = up[x] & pos
        above = (below_pos >> x) & 1
        row[4] += above
        row[5] += bool(P)
        row[6] += bool(P & one)
        row[7] += bool(P & M)
        assert bool(P) == bool(above), (word[w], word[x])
        if P and first_rise is None:
            first_rise = w, x
        if P & one and first_parity is None:
            first_parity = w, x
        if above and not (P & M):
            row[8] += 1
            if first_hit is None:
                first_hit = w, x

print("ball size:", N)
print("length tops tops_with_defect pairs zero_x positive_above P_nonempty P_has_one_J_descent P_meets_M hits")
for l, row in enumerate(rows):
    if row[0]:
        print(l, *row)
print("TOTAL", *map(sum, zip(*rows)))

case = first_hit or first_parity or first_rise
if case is not None:
    w, x = case
    print("first", "COUNTEREXAMPLE" if first_hit else
          "one-missing-descent case" if first_parity else "detected rise")
    V = {e}
    for s in word[w]:
        V |= {step(h, s) for h in V}
    assert V == {H[v] for v in bits(I[w])}

    # Independent reflection test on windows; return the left label t_{a,b}.
    def label(h, k):
        differing = [i for i in range(4) if h[i] != k[i]]
        if len(differing) != 2:
            return None
        i, j = differing
        if (k[i] - h[j]) % 4 or k[i] + k[j] != h[i] + h[j]:
            return None
        a, b = sorted((h[i], k[i]))
        shift = 4 * ((a - 1) // 4)
        return a - shift, b - shift

    def show(v):
        d = sum(label(H[v], k) is not None for k in V)
        assert d == L[v] + (up[v] & I[w]).bit_count()
        return ("".join(map(str, word[v])) or "e", H[v], L[v], D[v], d, d - L[w])

    print("fields: word window length J-descents degree defect")
    print("|I_w|", len(V), "w", show(w), "x", show(x))
    U = sorted(index[k] for k in V
               if label(H[x], k) is not None and L[index[k]] > L[x])
    assert U == list(bits(up[x] & I[w]))
    print("ALL upward reflection neighbors of x:")
    for y in U:
        info = show(y)
        print("left label", label(H[x], H[y]), info)
        if len(D[y]) == 1 and info[-1] > 0:
            s = 2 if D[y] == (0,) else 0
            lift = R[y][s]
            assert lift >= 0 and H[lift] in V and len(D[lift]) == 2
            assert L[lift] == L[y] + 1 and label(H[x], H[lift]) is None
            print("  maximal lift (not a reflection neighbor of x):", show(lift))
```
