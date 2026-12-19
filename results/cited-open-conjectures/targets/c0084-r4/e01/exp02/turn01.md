```python
from collections import Counter

def step(v, s):
    a, b, c = v
    return ((c - 3, b, a + 3), (b, a, c), (a, c, b))[s]

def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit

V = [(1, 2, 3)]
idx = {V[0]: 0}
word = [()]
parent = [-1]
for i, v in enumerate(V):
    if len(word[i]) == 30:
        continue
    for s in range(3):
        z = step(v, s)
        if z not in idx:
            idx[z] = len(V)
            V.append(z)
            word.append(word[i] + (s,))
            parent.append(i)

L = list(map(len, word))
N = len(V)
assert N == 1396
assert Counter(L) == {0: 1, **{n: 3*n for n in range(1, 31)}}
assert all(L[i] == sum(abs((v[k]-v[j])//3) for j, k in ((0,1),(0,2),(1,2)))
           for i, v in enumerate(V))
R = [[idx.get(step(v, s), -1) for s in range(3)] for v in V]
B = [1 << i for i in range(N)]
I = [1] * N
down = [0] * N
up = [0] * N
for i in range(1, N):
    prev = I[parent[i]]
    s = word[i][-1]
    I[i] = prev
    for j in bits(prev):
        k = R[j][s]
        assert k >= 0
        I[i] |= B[k]
    for omit in range(L[i]):
        k = 0
        for h, s in enumerate(word[i]):
            if h != omit:
                k = R[k][s]
                assert k >= 0
        assert L[k] < L[i] and I[i] & B[k]
        down[i] |= B[k]
        up[k] |= B[i]
    assert down[i].bit_count() == L[i]

# Independent all-pairs affine transposition test, with no bound on its shift.
def reflection(v, z):
    for i, j, h in ((0,1,2), (1,2,0), (2,0,1)):
        shift = z[i] - v[j]
        if z[h] == v[h] and shift % 3 == 0 and z[j] == v[i] - shift:
            return True
    return False

for i, v in enumerate(V):
    expected = sum(B[j] for j in range(i) if reflection(v, V[j]))
    assert down[i] == expected

M = sum(B[i] for i, (a,b,c) in enumerate(V) if a > b)
counts = Counter()
by_band = {}
examples = {}

def save(label, w, x, positives):
    key = (L[w], (up[x] & I[w]).bit_count(), L[x], w, x)
    if label not in examples or key < examples[label][0]:
        examples[label] = key, w, x, positives

for w in bits(M):
    iw = I[w]
    degree = {v: ((up[v] | down[v]) & iw).bit_count() for v in bits(iw)}
    assert min(degree.values()) >= L[w]
    assert sum(d-L[w] for d in degree.values()) == sum(2*L[v]-L[w] for v in degree)
    assert all(degree[R[v][1]] == d for v, d in degree.items())
    P = sum(B[v] for v, d in degree.items() if d > L[w])
    below_P = 0
    for v in bits(P):
        below_P |= I[v]
    counts["tops"] += 1
    counts["tops_with_positive_defect"] += bool(P)
    band = by_band.setdefault((L[w]-1)//5, Counter())
    for x in bits(iw & M):
        counts["eligible_pairs"] += 1
        if degree[x] != L[w]:
            continue
        counts["zero_pairs"] += 1
        if not (below_P & B[x]):
            continue
        counts["zero_with_positive_above"] += 1
        band["positive_above"] += 1
        pos = P & up[x]
        kept, lost = pos & M, pos & ~M
        counts["with_positive_up_neighbor"] += bool(pos)
        counts["with_positive_neighbor_losing_descent"] += bool(lost)
        counts["with_positive_neighbor_retaining_descent"] += bool(kept)
        if lost:
            band["losing_neighbor"] += 1
        if not kept:
            counts["direct_violations"] += 1
            band["violations"] += 1
            save("counterexample", w, x, P)
        if lost and not kept:
            counts["hypothesis_hits"] += 1
        elif lost and kept:
            save("mixed_neighbors", w, x, P)
        elif kept:
            save("retaining_only", w, x, P)

print("windows:", N)
for k in ("tops", "tops_with_positive_defect", "eligible_pairs", "zero_pairs",
          "zero_with_positive_above", "with_positive_up_neighbor",
          "with_positive_neighbor_losing_descent", "with_positive_neighbor_retaining_descent",
          "direct_violations", "hypothesis_hits"):
    print(k, counts[k])
print("top-length band: zero with positive above / with losing positive neighbor / violations")
for k, c in sorted(by_band.items()):
    print((5*k+1, 5*k+5), *(c[s] for s in ("positive_above","losing_neighbor","violations")))

for label in ("counterexample", "mixed_neighbors", "retaining_only"):
    if label not in examples:
        continue
    _, w, x, P = examples[label]
    iw = I[w]
    def row(v):
        return (V[v], ''.join(map(str, word[v])) or 'e', L[v],
                ((up[v] | down[v]) & iw).bit_count())
    print(label, "; rows = (window, reduced word, length, full interval degree)")
    print("w:", row(w), "x:", row(x), "interval size:", iw.bit_count())
    print("ALL upward neighbors retaining descent:", [row(v) for v in bits(up[x] & iw & M)])
    print("ALL upward neighbors losing descent:", [row(v) for v in bits(up[x] & iw & ~M)])
    lost = P & up[x] & ~M
    if lost:
        y = next(bits(lost))
        z = R[y][1]
        assert z >= 0 and iw & B[z] and I[z] & B[x] and M & B[z] and P & B[z]
        assert not reflection(V[x], V[z])
        print("positive y:", row(y), "maximal lift ys1:", row(z))
    else:
        print("positive witness above x:", row(next(v for v in bits(P) if I[v] & B[x])))
    break
```
