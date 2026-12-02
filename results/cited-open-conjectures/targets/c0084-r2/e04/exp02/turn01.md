```python
from collections import Counter

# 0 is the center; 1,2,3,4 are the commuting leaves. The key of g is
# g^{-1}rho in simple-coroot coordinates, with rho strictly dominant.
# Its stabilizer is trivial, and a negative coordinate is a right descent.
def moves(p):
    a, b, c, d, f = p
    return ((-a, b+a, c+a, d+a, f+a),
            (a+b, -b, c, d, f), (a+c, b, -c, d, f),
            (a+d, b, c, -d, f), (a+f, b, c, d, -f))

bound = 14
leaves = bytes((1, 2, 3, 4))
P = [(1, 1, 1, 1, 1)]
idx = {P[0]: 0}
word = [b'']
parent = [-1]
for g, p in enumerate(P):
    if len(word[g]) == bound + 4:
        break
    for j, k in enumerate(moves(p)):
        if k not in idx:
            idx[k] = len(P)
            P.append(k)
            parent.append(g)
            word.append(word[g] + bytes([j]))

R = [tuple(idx.get(k, -1) for k in moves(p)) for p in P]
length = list(map(len, word))

def walk(g, letters):
    for j in letters:
        g = R[g][j]
        assert g >= 0
    return g

def ideal(letters):
    I = {0}
    for j in letters:
        I |= {R[g][j] for g in I}
    assert -1 not in I
    return I

def show(letters):
    return ''.join('c1234'[j] for j in letters) or 'e'

# If a reduced word is Uj, its single-letter deletions are U and Hj
# for each single-letter deletion H of U. Do not filter by length drop.
down = [()]
for g in range(1, len(P)):
    u, j = parent[g], word[g][-1]
    D = (u,) + tuple(R[h][j] for h in down[u])
    assert len(set(D)) == length[g] and all(0 <= h < g for h in D)
    down.append(D)

x = walk(0, leaves)
refl = {g for g, D in enumerate(down) if 0 in D}
minimal = {g for g, p in enumerate(P) if all(a > 0 for a in p[1:])}
maximal = {g for g, p in enumerate(P) if all(a < 0 for a in p[1:])}

rows = [[0]*6 for _ in range(bound+1)]
base_defects = Counter()
detector_counts = Counter()
example = {}
for v in sorted(minimal):
    n = length[v]
    if n > bound:
        break
    row = rows[n]
    row[0] += 1
    w = walk(v, leaves)
    L = length[w]
    assert L == n+4 and w in maximal
    inv = walk(0, reversed(word[w]))
    if P[inv][0] >= 0:
        continue
    row[1] += 1
    I = ideal(word[v] + leaves)
    labels = I & refl
    qx = len(labels) - L
    assert qx >= 0
    base_defects[n, qx] += 1
    if qx:
        continue
    row[2] += 1

    V = I & minimal
    maxima = I & maximal
    total = sum(2*length[h] - n for h in V)
    assert total >= 0 and len(I) == 16*len(V) == 16*len(maxima)
    row[3] += int(total > 0)

    deg = {g: length[g] for g in I}
    for g in I:
        for h in down[g]:
            deg[h] += 1
    assert deg[0] == deg[x] == L and min(deg.values()) == L
    assert all(deg[R[g][j]] == deg[g] for g in I for j in leaves)
    assert sum(deg[g]-L for g in maxima) == total

    eligible = {walk(t, leaves): t for t in labels & minimal}
    assert set(eligible) == {g for g in maxima if x in down[g]}
    assert all(deg[g] == deg[t] for g, t in eligible.items())
    assert x in I and walk(0, bytes([0])+leaves) in eligible
    assert deg[walk(0, bytes([0])+leaves)] == L
    positive = sum(deg[g] > L for g in eligible)
    if total:
        detector_counts[positive] += 1
        row[4 if positive else 5] += 1

    kind = ('counterexample' if not positive else 'detected') if total else 'regular'
    score = (positive, n) if total else (-n, 0)
    if kind not in example or score < example[kind][0]:
        z = min((g for g in maxima if deg[g] > L), default=None)
        if z is not None:
            assert x in ideal(word[z])
        example[kind] = score, dict(
            x=show(leaves), v=show(word[v]), w=show(word[v]+leaves),
            length=L, interval_size=len(I), quotient_size=len(V),
            quotient_rank_counts=sorted(Counter(length[h] for h in V).items()),
            quotient_defect_sum=total, degree_at_x=deg[x],
            z_and_degree=None if z is None else (show(word[z]), deg[z]),
            eligible_t_tx_degree=[(show(word[t]), show(word[t]+leaves), deg[g])
                                  for g,t in sorted(eligible.items(), key=lambda it: it[1])])

print("n | minimal v | c-left-descent tops | zero base | positive sum | detected | failed")
for n, row in enumerate(rows):
    print(n, *row)
print("totals", *map(sum, zip(*rows)))
print("base defect distribution for c-left-descent tops:",
      sorted(Counter({q: sum(k for (n,d), k in base_defects.items() if d == q)
                      for _,q in base_defects}).items()))
print("critical tops by number of positive eligible neighbors:", sorted(detector_counts.items()))
for kind, (_, data) in example.items():
    print(kind, data)
```
