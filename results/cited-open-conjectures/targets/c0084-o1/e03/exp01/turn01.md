```python
from collections import Counter, defaultdict

# Ordinary affine G2: m01=3, m12=6, m02=2. Words multiply left to right.
A = ((2, -1, 0), (-1, 2, -1), (0, -3, 2))
I = (1, 0, 0, 0, 1, 0, 0, 0, 1)
B = 28

def right(M, i):
    return tuple(M[r+c] - M[r+i]*A[i][c]
                 for r in (0, 3, 6) for c in range(3))

def mul(P, Q):
    return tuple(P[r]*Q[c] + P[r+1]*Q[c+3] + P[r+2]*Q[c+6]
                 for r in (0, 3, 6) for c in range(3))

# BFS in the faithful simple-root representation gives exact Coxeter lengths.
mat, word, idx, step = [I], [()], {I: 0}, []
for v, M in enumerate(mat):
    row = []
    for i in range(3):
        N = right(M, i)
        j = idx.get(N, -1)
        if j == -1 and len(word[v]) < B:
            j = len(mat)
            mat.append(N)
            word.append(word[v] + (i,))
            idx[N] = j
        row.append(j)
    step.append(row)
L = list(map(len, word))

def evaluate(a):
    v = 0
    for i in a:
        v = step[v][i]
        assert v >= 0
    return v

def name(v):
    return ''.join(map(str, word[v])) or 'e'

down, covers = [], []
for v, a in enumerate(word):
    D = {evaluate(a[:i] + a[i+1:]) for i in range(len(a))}
    assert len(D) == L[v] and all((L[v]-L[z]) % 2 == 1 and L[z] < L[v] for z in D)
    down.append(D)
    covers.append({z for z in D if L[z] == L[v]-1})

# Independent star check: explicitly multiply by conjugated simple reflections.
# Every descending edge from a word of length <=28 has a label p*s_i*p^-1
# with p a prefix of length <=27, so this finite set suffices at both endpoints.
T = set()
for p, a in enumerate(word):
    if L[p] < B:
        inv = mat[evaluate(reversed(a))]
        for i in range(3):
            T.add(mul(right(mat[p], i), inv))
global_up = []
for v, M in enumerate(mat):
    nbr = {idx[N] for t in T if (N := mul(t, M)) in idx}
    assert {z for z in nbr if L[z] < L[v]} == down[v]
    global_up.append({z for z in nbr if L[z] > L[v]})

totals, ux_defects, wx_defects = Counter(), Counter(), Counter()
detectors, profiles, by_length = Counter(), Counter(), defaultdict(Counter)
first_u = best = best_count = None

for w, a in enumerate(word):
    desc = [i for i, z in enumerate(step[w]) if z >= 0 and L[z] < L[w]]
    if len(desc) != 1:
        continue
    # The previously specified G2 quotient ray starts at minimal length 39.
    # Do not discard an entire descent class. J is empty for every computation.
    totals['one-descent tops'] += 1
    if L[w] < 5:
        continue
    totals['tops reaching depth 5'] += 1
    if L[w] >= 6:
        totals['tops reaching depth 6'] += 1

    layers = [{w}]
    for d in range(min(6, L[w])):
        layers.append({z for y in layers[-1] for z in covers[y]})
    depth = {z: d for d, layer in enumerate(layers) for z in layer}
    U = {z: set() for z in depth}
    for y in depth:
        for z in down[y]:
            if z in depth:
                U[z].add(y)
    q = {z: len(U[z])-depth[z] for z in depth}
    assert min(q.values()) >= 0

    ideal = {0}
    for i in a:
        ideal |= {step[z][i] for z in ideal}
    assert -1 not in ideal
    assert set(depth) == {z for z in ideal if L[w]-L[z] <= 6}
    assert all(U[z] == global_up[z] & ideal for z in depth)

    us = {}
    for u in sorted(layers[5]):
        totals['depth-5 (w,u)'] += 1
        if q[u]:
            continue
        totals['zero depth-5 (w,u)'] += 1
        pos = sorted(y for y in U[u] if depth[y] == 4 and q[y] > 0)
        if len(pos) == 2:
            assert set(pos) == {y for y in U[u] if q[y] > 0}
            us[u] = pos
    if not us:
        continue
    totals['tops with qualifying u'] += 1
    totals['qualifying (w,u)'] += len(us)
    by_length[L[w]]['u'] += len(us)

    def row(y):
        return (name(y), depth[y], len(U[y]), q[y])

    parents = defaultdict(list)
    for u, pos in us.items():
        if first_u is None:
            first_u = (name(w), row(u), list(map(row, pos)),
                       [row(x) for x in sorted(covers[u])])
        for x in sorted(covers[u]):
            assert depth[x] == 6
            ux_defects[q[x]] += 1
            parents[x].append(u)
    for x, eligible_us in parents.items():
        wx_defects[q[x]] += 1
        if q[x] != 0:
            continue
        positive = [y for y in U[x] if q[y] > 0]
        k = len(positive)
        detectors[k] += 1
        profiles[tuple(sum(depth[y] == d for y in positive) for d in (5, 3, 1))] += 1
        by_length[L[w]]['zero x'] += 1
        if best_count is None or k < best_count:
            best_count = k
            u = eligible_us[0]
            best = dict(w=name(w), x=row(x), u=row(u),
                        positive_covers_of_u=list(map(row, us[u])),
                        complete_Ux=[row(y) for y in sorted(U[x])])

print("ball size:", len(mat))
print("totals:", dict(totals))
print("q(x) histogram counting (w,u,x):", sorted(ux_defects.items()))
print("q(x) histogram counting distinct (w,x):", sorted(wx_defects.items()))
print("positive-neighbor histogram among distinct eligible zero (w,x):", sorted(detectors.items()))
print("positive-neighbor profiles (depth 5,3,1):", sorted(profiles.items()))
print("by top length (length, qualifying u, distinct eligible zero x):",
      [(n, c['u'], c['zero x']) for n, c in sorted(by_length.items())])
print("rows are (reduced word, corank, upward count, defect)")
print("first qualifying (w,u,positive covers,all lower covers):", first_u)
print("minimum (None means no eligible zero x):", best_count)
print("minimum-attaining instance:", best)
```
