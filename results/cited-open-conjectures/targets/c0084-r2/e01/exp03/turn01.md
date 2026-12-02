```python
from collections import Counter
from itertools import combinations

L = 12
A = ((2, -1, 0), (-2, 2, -1), (0, -3, 2))
identity = (1, 0, 0, 0, 1, 0, 0, 0, 1)

def right(M, i):
    # S_i = Id - e_i A[i,:], in the column simple-root convention.
    return tuple(M[3*r+c] - M[3*r+i]*A[i][c]
                 for r in range(3) for c in range(3))

# BFS gives one reduced word per distinct integer matrix, in length order.
mat, word, parent = [identity], [()], [-1]
index = {identity: 0}
for v, M in enumerate(mat):
    if len(word[v]) == L:
        break
    for i in range(3):
        N = right(M, i)
        if N not in index:
            index[N] = len(mat)
            mat.append(N)
            word.append(word[v] + (i,))
            parent.append(v)

n = len(mat)
length = list(map(len, word))
step = [tuple(index.get(right(M, i), -1) for i in range(3)) for M in mat]
maxJ = {v for v in range(n) if step[v][1] >= 0 and length[step[v][1]] < length[v]}

def product(a):
    v = 0
    for i in a:
        v = step[v][i]
        assert v >= 0
    return v

ideal = [{0}]
down = [set()]
up = [set() for _ in mat]
for v in range(1, n):
    a = word[v]
    prefix = ideal[parent[v]]
    I = prefix | {step[b][a[-1]] for b in prefix}
    assert -1 not in I
    ideal.append(I)
    D = {product(a[:k] + a[k+1:]) for k in range(len(a))}
    assert len(D) == length[v] and D <= I and all(length[b] < length[v] for b in D)
    down.append(D)
    for b in D:
        up[b].add(v)

keys = ("tops", "tops_with_P", "bases", "bases_below_P", "positive_bases",
        "zero_bases_below_P", "unrestricted_misses", "parabolic_misses",
        "eligible_witnesses_only_at_noncover_neighbors")
stats = [Counter() for _ in range(L+1)]
first = {}
for w in range(n):
    if w not in maxJ or len(set(word[w])) != 3:
        continue
    l, I = length[w], ideal[w]
    c = stats[l]
    c["tops"] += 1
    deg = {v: len(down[v]) + len(up[v] & I) for v in I}
    assert min(deg.values()) == l
    assert all(step[v][1] in I and deg[v] == deg[step[v][1]] for v in I)
    P = {v for v in I if deg[v] > l}
    c["tops_with_P"] += bool(P)
    closure = {b for z in P for b in ideal[z]}
    bases = I & maxJ
    c["bases"] += len(bases)
    c["bases_below_P"] += len(bases & closure)
    c["positive_bases"] += len(bases & P)
    for x in sorted((bases & closure) - P):
        c["zero_bases_below_P"] += 1
        witnesses = up[x] & P
        eligible = witnesses & maxJ
        c["unrestricted_misses"] += not witnesses
        c["parabolic_misses"] += not eligible
        long_only = bool(eligible) and all(length[y] > length[x]+1 for y in eligible)
        c["eligible_witnesses_only_at_noncover_neighbors"] += long_only
        for tag, condition in (("unrestricted_miss", not witnesses),
                               ("parabolic_miss", not eligible),
                               ("long_only", long_only), ("detected", bool(eligible))):
            if condition and tag not in first:
                z = min(v for v in P if x in ideal[v])
                first[tag] = (w, x, z)

print("Length spheres, including tops not selected:", sorted(Counter(length).items()))
print("columns:", *keys)
for l, c in enumerate(stats):
    if c["tops"]:
        print(l, *(c[k] for k in keys))
total = sum(stats, Counter())
print("TOTAL", *(total[k] for k in keys))

def subpositions(a, target):
    return next(pos for pos in combinations(range(len(a)), length[target])
                if product(tuple(a[i] for i in pos)) == target)

def name(v):
    return ''.join(map(str, word[v])) or 'e'

def certificate(tag):
    w, x, z = first[tag]
    I = ideal[w]
    def row(v):
        return (name(v), length[v], len(up[v] & I),
                length[v] + len(up[v] & I), v in maxJ)
    zp = subpositions(word[w], z)
    xp = subpositions(tuple(word[w][i] for i in zp), x)
    print(tag, "w =", name(w), "|I_w| =", len(I))
    print("positions in w (1-based): x =", tuple(zp[j]+1 for j in xp),
          "z =", tuple(i+1 for i in zp))
    print("rows: (word, length, upward_count, full_degree, in_MJ)")
    print("x =", row(x), "z =", row(z))
    print("all upward neighbors of x:", [row(y) for y in sorted(up[x] & I)])

seen = set()
for tag in ("unrestricted_miss", "parabolic_miss", "long_only", "detected"):
    if tag in first and first[tag] not in seen:
        certificate(tag)
        seen.add(first[tag])
```
