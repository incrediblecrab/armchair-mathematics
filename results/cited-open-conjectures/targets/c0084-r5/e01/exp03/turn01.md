```python
from collections import Counter, defaultdict
from itertools import combinations

J = (1 << 1) | (1 << 3)
pairs = list(combinations(range(4), 2))

def steps(v):
    a, b, c, d = v
    return ((d-4, b, c, a+4), (b, a, c, d),
            (a, c, b, d), (a, b, d, c))

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length() - 1
        m ^= b

V = [(1, 2, 3, 4)]
idx = {V[0]: 0}
L, word = [0], [()]
for u, v in enumerate(V):
    if L[u] == 18:
        continue
    for s, z in enumerate(steps(v)):
        if z not in idx:
            idx[z] = len(V)
            V.append(z)
            L.append(L[u] + 1)
            word.append(word[u] + (s,))
assert all(L[u] == sum(abs((v[j]-v[i])//4) for i, j in pairs)
           for u, v in enumerate(V))

D = [int(d-4 > a) | (int(a>b)<<1) | (int(b>c)<<2) | (int(c>d)<<3)
     for a,b,c,d in V]
rs = [tuple(idx.get(z, -1) for z in steps(v)) for v in V]

# Right reflection: two entries (a,b) become (b+4k,a-4k).
# Matching the two fixed entries and the swapped residues is sufficient:
# all windows have the same sum. Left labels are obtained by conjugation.
N = [0] * len(V)
for i,j in pairs:
    h,k = sorted(set(range(4)) - {i,j})
    seen = defaultdict(list)
    for u,v in enumerate(V):
        fixed = (v[h], v[k])
        a,b = v[i] % 4, v[j] % 4
        for z in seen.get(fixed + (b,a), ()):
            assert L[z] < L[u]
            N[u] |= 1 << z
            N[z] |= 1 << u
        seen[fixed + (a,b)].append(u)

I = []
for u in range(len(V)):
    down = N[u] & ((1 << u)-1)
    assert down.bit_count() == L[u]
    ideal = 1 << u
    for z in bits(down):
        if L[z] + 1 == L[u]:
            ideal |= I[z]
    I.append(ideal)

stats = [Counter() for _ in range(19)]
patterns, incidences = Counter(), Counter()
best_rank, sample = 0, None

for w in range(len(V)):
    if D[w] != J:
        continue
    l = L[w]
    st = stats[l]
    st["tops"] += 1
    st["full_support"] += len(set(word[w])) == 4

    # Independently check this interval by the reduced subword criterion.
    sub = {0}
    for s in word[w]:
        sub |= {rs[u][s] for u in sub}
    assert -1 not in sub and sub == set(bits(I[w]))

    deg = {u: (N[u] & I[w]).bit_count() for u in sub}
    assert min(deg.values()) >= l
    positive, below_positive = 0, 0
    for u,d in deg.items():
        if d > l:
            positive |= 1 << u
            below_positive |= I[u]

    for x in sorted(sub):
        if D[x] & J != J:
            continue
        st["pairs"] += 1
        if deg[x] != l:
            continue
        st["zero"] += 1
        up = N[x] & I[w] & ~((1 << (x+1))-1)
        pos_up = up & positive
        masks = Counter(D[y] & J for y in bits(pos_up))
        patterns[tuple(sorted(masks))] += 1
        incidences.update(masks)
        if not (below_positive >> x) & 1:
            assert not pos_up
            continue
        st["active"] += 1
        st["ordinary"] += bool(pos_up)
        both = 2 in masks and 8 in masks
        hidden = J not in masks
        st["both"] += both
        st["hidden"] += hidden
        st["target"] += both and hidden
        rank = (5 if both and hidden else 4 if hidden else 3 if both
                else 2 if 2 in masks or 8 in masks else 1)
        if rank > best_rank:
            best_rank = rank
            z = next(z for z in bits(positive) if (I[z] >> x) & 1)
            sample = (w, x, z, deg, up, masks)

print("ball vertices, reflection edges:", len(V), sum(n.bit_count() for n in N)//2)
cols = "tops full_support pairs zero active ordinary both hidden target".split()
print("length", *cols)
for l,st in enumerate(stats):
    if st:
        print(l, *(st[c] for c in cols))
print("total", *(sum(st[c] for st in stats) for c in cols))
print("positive-neighbor mask incidences (2=s1, 8=s3, 10=both):", sorted(incidences.items()))
print("mask sets across zero-defect pairs:", sorted(patterns.items()))

if sample:
    w,x,z,deg,up,masks = sample
    print("sample rank (5=target, 4=other counterexample, <=3=not counterexample):", best_rank)
    print("w, reduced word, length, interval size:", V[w], word[w], L[w], len(deg))
    print("x, length, degree:", V[x], L[x], deg[x])
    print("positive z >= x, length, degree:", V[z], L[z], deg[z])
    print("positive-neighbor mask histogram:", sorted(masks.items()))
    print("ALL upward neighbors: window, length, full degree, J-mask, left t_(a,b)")
    for y in bits(up):
        i = next(i for i in range(4) if V[x][i] != V[y][i])
        lo,hi = sorted((V[x][i], V[y][i]))
        a = 1 + (lo-1) % 4
        print(V[y], L[y], deg[y], D[y] & J, (a, a+hi-lo))
```
