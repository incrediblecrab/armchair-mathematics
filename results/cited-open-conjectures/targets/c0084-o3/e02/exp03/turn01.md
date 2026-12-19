```python
from collections import Counter
from functools import cache

L = 12
A = ((2, -1, -1), (-1, 2, -1), (-3, -3, 2))
E = (1, 0, 0, 0, 1, 0, 0, 0, 1)
S = [tuple(int(i == j) - int(i == k) * A[k][j]
           for i in range(3) for j in range(3)) for k in range(3)]

def mul(u, v):
    return tuple(u[i]*v[j] + u[i+1]*v[j+3] + u[i+2]*v[j+6]
                 for i in (0, 3, 6) for j in range(3))

def matrix(word):
    u = E
    for s in word:
        u = mul(u, S[s])
    return u

def members(mask):
    while mask:
        b = mask & -mask
        yield b.bit_length() - 1
        mask ^= b

def positive_columns_ab(m):
    return all(m[i+j] >= 0 for i in (0, 3, 6) for j in (0, 1))

# BFS in the faithful integral root representation gives reduced words and lengths.
mats, words, parent = [E], [()], [None]
index, right = {E: 0}, []
for i, m in enumerate(mats):
    if len(words[i]) == L:
        break
    row = []
    for s in range(3):
        n = mul(m, S[s])
        if n not in index:
            index[n] = len(mats)
            mats.append(n)
            words.append(words[i] + (s,))
            parent.append((i, s))
        row.append(index[n])
    right.append(row)

N = len(words)
length = list(map(len, words))
bit = [1 << i for i in range(N)]
def name(i):
    return ''.join('abc'[s] for s in words[i]) or 'e'

interval = [1] * N
up, down = [0]*N, [0]*N
for u in range(1, N):
    p, s = parent[u]
    I = interval[p]
    for v in members(interval[p]):
        I |= bit[right[v][s]]
    interval[u] = I
    # Delete one letter, retaining the group product even when not reduced.
    for j in range(length[u]):
        v = 0
        for k in words[u][:j] + words[u][j+1:]:
            v = right[v][k]
        down[u] |= bit[v]
        up[v] |= bit[u]
    assert down[u].bit_count() == length[u] and not (down[u] & ~I)

groups, rows = {}, []
small_y = [i for i in range(N) if length[i] <= 5]
inverse = {i: matrix(reversed(words[i])) for i in small_y}
minima = Counter()
for g in small_y:
    G = mats[g]
    if length[g] > 3 or not positive_columns_ab(G):
        continue
    r, s = (mul(mul(G, t), inverse[g]) for t in S[:2])
    key = frozenset((r, s))
    if key == frozenset(S[:2]) or key in groups:
        continue
    groups[key] = g
    rs, sr = mul(r, s), mul(s, r)
    apex = mul(rs, r)
    assert apex == mul(sr, s) and mul(rs, sr) == E
    for y in small_y:
        if not positive_columns_ab(mul(inverse[y], G)):
            continue
        minima[name(g)] += 1
        ids = [index.get(mul(h, mats[y])) for h in (r, s, rs, sr, apex)]
        ry, sy, rsy, sry, top = ids
        if rsy is None or sry is None:
            continue
        assert ry is not None and sy is not None
        need = bit[rsy] | bit[sry]
        forbid = 0 if top is None else bit[top]
        rows.append((need, forbid, g, y, ry, sy, rsy, sry, top))

print("tops by length:", sorted(Counter(length).items()))
print("coset minima by conjugator:", sorted(minima.items()))
print("distinct (H,y) with both length-two vertices in length ball:", len(rows))

def defects(w):
    I = interval[w]
    return {v: length[v] + (up[v] & I).bit_count() - length[w] for v in members(I)}

by_length, qy_hist, qx_hist, alternatives = Counter(), Counter(), Counter(), Counter()
tops_with_slice, tops_with_zero_y, distinct_wx = set(), set(), set()
unique_alternatives = Counter()
with_zero_pred = 0
slice_example = pred_example = None
for w, I in enumerate(interval):
    hits = [row for row in rows if I & row[0] == row[0] and not (I & row[1])]
    if not hits:
        continue
    tops_with_slice.add(w)
    q = defects(w)
    assert min(q.values()) >= 0
    positive = sum(bit[v] for v in q if q[v] > 0)
    for _, _, g, y, ry, sy, rsy, sry, top in hits:
        assert all(v in q for v in (y, ry, sy, rsy, sry)) and top not in q
        assert (down[ry] & down[sy] & bit[y]) and (up[ry] & up[sy] & bit[rsy]) and (up[ry] & up[sy] & bit[sry])
        data = (w, g, y, ry, sy, rsy, sry, top)
        by_length[length[w], "forced"] += 1
        qy_hist[q[y]] += 1
        item = ((q[y], length[w], w, g, y), data)
        if slice_example is None or item[0] < slice_example[0]:
            slice_example = item
        if q[y] != 0:
            continue
        assert min(q[ry], q[sy]) > 0
        tops_with_zero_y.add(w)
        by_length[length[w], "zero_y"] += 1
        any_zero_pred = False
        for x in members(down[y]):
            qx_hist[q[x]] += 1
            if q[x] != 0:
                continue
            any_zero_pred = True
            assert not (up[x] & (bit[ry] | bit[sy]))
            k = (up[x] & positive).bit_count()
            alternatives[k] += 1
            by_length[length[w], "zero_x_incidence"] += 1
            if (w, x) not in distinct_wx:
                distinct_wx.add((w, x))
                unique_alternatives[k] += 1
            item = ((k, length[w], w, g, y, x), data, x)
            if pred_example is None or item[0] < pred_example[0]:
                pred_example = item
        with_zero_pred += any_zero_pred

print("by top length (length, forced slices, zero-y slices, zero-x incidences):",
      [(j, *(by_length[j,k] for k in ("forced", "zero_y", "zero_x_incidence")))
       for j in range(L+1) if by_length[j,"forced"]])
print("forced slices:", sum(qy_hist.values()), "distinct tops:", len(tops_with_slice),
      "q(y) histogram:", sorted(qy_hist.items()))
print("zero-y slices:", qy_hist[0], "distinct tops:", len(tops_with_zero_y),
      "slices with a zero predecessor:", with_zero_pred)
print("q(x) over all reflection predecessors of zero-y slices:", sorted(qx_hist.items()))
print("positive upward neighbors at zero x (number: incidences):", sorted(alternatives.items()))
print("same histogram over distinct (w,x):", sorted(unique_alternatives.items()))
print("counterexample incidences:", alternatives[0])

# Independent check on the most informative example: ordinary R-polynomial
# recursion at q=1, using R_{u,v}(1) = [u=v].
@cache
def Rprime(u, v):
    if u == v or not (interval[v] & bit[u]):
        return 0
    p, s = parent[v]
    us = right[u][s]
    if length[us] < length[u]:
        return Rprime(us, p)
    return Rprime(us, p) + int(us == p) + int(u == p)

if slice_example is not None:
    data = pred_example[1] if pred_example is not None else slice_example[1]
    w, g, y, ry, sy, rsy, sry, top = data
    q = defects(w)
    print("example w,g:", name(w), name(g))
    print("slice (role, word, degree, defect):",
          [(role, name(v), length[w]+q[v], q[v]) for role, v in
           zip(("y","ry","sy","rsy","sry"), (y,ry,sy,rsy,sry))])
    print("apex excluded:", name(top) if top is not None else
          ''.join('abc'[s] for s in words[g]+(0,1,0)+words[g][::-1]+words[y])+" (unreduced word)")
    check = [y, ry, sy]
    if pred_example is not None:
        x = pred_example[2]
        check.append(x)
        print("predecessor x, degree, defect:", name(x), length[w]+q[x], q[x])
        print("complete upward list at x (word, degree, defect):",
              [(name(v), length[w]+q[v], q[v]) for v in members(up[x] & interval[w])])
    elif down[y]:
        print("predecessors of example minimum (word, defect):", [(name(x), q[x]) for x in members(down[y])])
    for u in check:
        via_R = 0
        for v in members(interval[w]):
            d = Rprime(u, v)
            assert d in (0, 1)
            if d:
                via_R |= bit[v]
        assert via_R == up[u] & interval[w]
    print("R' upward-list agreement at:", [name(u) for u in check])
```
