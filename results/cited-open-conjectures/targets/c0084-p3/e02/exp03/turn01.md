```python
from collections import Counter

A = ((2, -1, -2), (-1, 2, -2), (-1, -1, 2))
J = (1, 2)
suffix = (1, 2, 1, 2)
bound = 11
L = bound + len(suffix)

# Column-major matrices. Column j of g*s_i is g(alpha_j - a_ij*alpha_i).
def right_mul(g, i):
    return tuple(g[3*j+k] - A[i][j]*g[3*i+k]
                 for j in range(3) for k in range(3))

identity = (1, 0, 0, 0, 1, 0, 0, 0, 1)
mat, word, index, R = [identity], [()], {identity: 0}, []
for v, g in enumerate(mat):  # FIFO breadth-first enumeration
    row = []
    for s in range(3):
        h = right_mul(g, s)
        if h not in index and len(word[v]) < L:
            index[h] = len(mat)
            mat.append(h)
            word.append(word[v] + (s,))
        row.append(index.get(h, -1))
    R.append(tuple(row))

length = list(map(len, word))

def descent(v, s):
    j = R[v][s]
    return j >= 0 and length[j] < length[v]

def product(digits):
    v = 0
    for s in digits:
        v = R[v][s]
        assert v >= 0
    return v

def show(v):
    return ''.join(map(str, word[v])) or 'e'

maximal = {v for v in range(len(mat)) if all(descent(v, s) for s in J)}
tops = []
for u in range(len(mat)):
    if length[u] <= bound and not any(descent(u, s) for s in J):
        w = product(word[u] + suffix)
        assert length[w] == length[u] + 4
        tops.append((u, w))
assert len(tops) == len(maximal) and {w for _, w in tops} == maximal

# Strong exchange: all downward reflection neighbors are single deletions.
# For p*s append s to every deletion product of p, and include p itself.
down, covers = [()], [()]
for v in range(1, len(mat)):
    s = word[v][-1]
    p = R[v][s]
    D = (p,) + tuple(R[z][s] for z in down[p])
    assert len(set(D)) == length[v]
    assert all(z >= 0 and length[z] < length[v] for z in D)
    down.append(D)
    covers.append(tuple(z for z in D if length[z] == length[v]-1))

def interval(v):
    I = {0}
    for s in word[v]:
        I = I | {R[a][s] for a in I}
    assert -1 not in I
    return I

def embedding(v, top):
    positions = []
    for i in reversed(range(length[top])):
        s = word[top][i]
        if descent(v, s):
            positions.append(i + 1)
            v = R[v][s]
    assert v == 0
    return positions[::-1]

stats = [Counter() for _ in range(bound+1)]
examples = {}
for u, w in tops:
    st = stats[length[u]]
    st['tops'] += 1
    I = interval(w)
    M = maximal & I
    assert len(I) == 8 * len(M)
    degree = {v: length[v] for v in I}
    eligible = {x: [] for x in M}
    for y in I:
        for x in down[y]:
            degree[x] += 1
            if y in M and x in M:
                eligible[x].append(y)
    assert min(degree.values()) >= length[w] and degree[w] == length[w]
    assert all(degree[v] == degree[R[v][s]] for v in I for s in J)

    witness = {v: [None, None] for v in I}
    for y in M:
        if degree[y] > length[w]:
            witness[y][length[y] % 2] = y
    for y in sorted(I, reverse=True):  # BFS IDs increase with length
        for z in covers[y]:
            for p in (0, 1):
                if witness[z][p] is None:
                    witness[z][p] = witness[y][p]

    for x in sorted(M):
        st['pairs'] += 1
        if degree[x] != length[w]:
            st['positive_at_x'] += 1
            continue
        st['zero_at_x'] += 1
        p = length[x] % 2
        same, other = witness[x][p], witness[x][1-p]
        if same is None and other is None:
            continue
        st['positive_above_zero'] += 1
        category = ('opposite_only' if same is None else
                    'same_only' if other is None else 'both')
        st[category] += 1
        E = sorted(eligible[x])
        detectors = [y for y in E if degree[y] > length[w]]
        assert all(length[y] % 2 != p for y in E)
        if not detectors:
            st['no_detector'] += 1
        elif len(detectors) == 1:
            st['one_detector'] += 1

        key = ('parity_counterexample' if category == 'same_only' else
               'other_counterexample' if not detectors else 'detected_example')
        if key not in examples:
            positive = sorted(y for y in M if degree[y] > length[w] and x in interval(y))
            assert {length[y] % 2 for y in positive} == {
                k for k in (0, 1) if witness[x][k] is not None}
            z = same if same is not None else other
            examples[key] = dict(
                u=show(u), w=show(w), x=show(x), z=show(z),
                lengths=(length[w], length[x], length[z]),
                full_degrees_w_x_z=(degree[w], degree[x], degree[z]),
                x_in_z_positions=embedding(x, z), z_in_w_positions=embedding(z, w),
                interval_size=len(I), maximal_count=len(M),
                positive_maximal_above_x=[(show(y), degree[y]) for y in positive],
                all_eligible_neighbors=[(show(y), degree[y]) for y in E])

print('u_length: tops, pairs, zero_at_x, positive_above_zero, same_only, opposite_only, both, no_detector')
fields = 'tops pairs zero_at_x positive_above_zero same_only opposite_only both no_detector'.split()
for k, st in enumerate(stats):
    print(k, *(st[f] for f in fields))
for b in (9, 11):
    total = sum(stats[:b+1], Counter())
    print('cumulative', b, {f: total[f] for f in fields + ['positive_at_x', 'one_detector']})
for key, example in examples.items():
    print(key, example)
```
