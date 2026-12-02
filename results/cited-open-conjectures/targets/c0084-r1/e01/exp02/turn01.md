```python
from itertools import combinations

B = 14
e = (1, 2, 3, 4)

def step(h, s):
    a, b, c, d = h
    return ((d-4, b, c, a), (b, a, c, d), (a, c, b, d), (a, b, d, c))[s]

def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit

# Breadth-first search gives one reduced word per affine window.
H, word, parent, index = [e], [()], [-1], {e: 0}
for v, h in enumerate(H):
    if len(word[v]) == B:
        continue
    for s in range(4):
        k = step(h, s)
        if k not in index:
            index[k] = len(H)
            H.append(k)
            word.append(word[v] + (s,))
            parent.append(v)

N = len(H)
L = list(map(len, word))
R = [[index.get(step(h, s), -1) for s in range(4)] for h in H]
Jdesc = [int(d-4 > a) + int(b > c) for a, b, c, d in H]
M = sum(1 << v for v in range(N) if Jdesc[v] == 2)
one = sum(1 << v for v in range(N) if Jdesc[v] == 1)
I, up = [1] * N, [0] * N

for v, h in enumerate(H):
    assert L[v] == sum(abs((h[j]-h[i]) // 4) for i, j in combinations(range(4), 2))
    if not v:
        continue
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
        for a in word[v][:i] + word[v][i+1:]:
            u = R[u][a]
            assert u >= 0
        down.add(u)
    assert len(down) == L[v]
    for u in down:
        assert L[u] < L[v] and (iw >> u) & 1
        up[u] |= 1 << v

# Also compute the entire lower closure of the positive vertices in each I_w.
# This tests "positive somewhere above x" independently of ordinary lookup.
rows = [[0]*8 for _ in range(B+1)]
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

    for x in bits(iw & M):
        row[1] += 1
        if (pos >> x) & 1:
            continue
        row[2] += 1
        P = up[x] & pos
        above = (below_pos >> x) & 1
        row[3] += above
        row[4] += bool(P)
        row[5] += bool(P & one)
        row[6] += bool(P & M)
        assert bool(P) == bool(above), (word[w], word[x])
        if P and first_rise is None:
            first_rise = w, x
        if P & one and first_parity is None:
            first_parity = w, x
        if above and not (P & M):
            row[7] += 1
            if first_hit is None:
                first_hit = w, x

print("ball size:", N)
print("length: tops pairs zero_x positive_above P_nonempty P_has_one_J_descent P_meets_M hits")
for l, row in enumerate(rows):
    if row[0]:
        print(l, *row)
print("TOTAL", *map(sum, zip(*rows)))

case = first_hit or first_parity or first_rise
if case is not None:
    w, x = case
    print("first", "COUNTEREXAMPLE" if first_hit else "one-missing-descent case" if first_parity else "detected rise")
    # Independent certificate: rebuild the interval from subwords, and test
    # reflections directly. A right affine transposition swaps two residues
    # with opposite shifts by multiples of 4; conjugation gives a left label.
    V = {e}
    for s in word[w]:
        V |= {step(h, s) for h in V}
    assert V == {H[v] for v in bits(I[w])}

    def reflected(h, k):
        differing = [i for i in range(4) if h[i] != k[i]]
        if len(differing) != 2:
            return False
        i, j = differing
        return (k[i]-h[j]) % 4 == 0 and k[i]+k[j] == h[i]+h[j]

    def desc(v):
        return "".join(str(s) for s in (0, 2) if step(H[v], s) in index
                       and L[index[step(H[v], s)]] < L[v]) or "-"

    def show(v):
        d = sum(reflected(H[v], k) for k in V)
        assert d == L[v] + (up[v] & I[w]).bit_count()
        return ("".join(map(str, word[v])) or "e", H[v], L[v], desc(v), d, d-L[w])

    print("fields: word window length J-descents degree defect")
    print("|I_w|", len(V), "w", show(w), "x", show(x))
    U = sorted(index[k] for k in V if reflected(H[x], k) and L[index[k]] > L[x])
    assert U == list(bits(up[x] & I[w]))
    print("ALL upward reflection neighbors of x:")
    for y in U:
        print(show(y))
        if Jdesc[y] == 1 and show(y)[-1] > 0:
            s = 2 if desc(y) == "0" else 0
            lift = R[y][s]
            assert lift >= 0 and H[lift] in V and Jdesc[lift] == 2
            print("  maximal lift:", show(lift), "reflection neighbor of x:", reflected(H[x], H[lift]))
```
