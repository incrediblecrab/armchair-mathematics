```python
from collections import Counter

# Columns are images of the simple roots. diag(1,2,6) symmetrizes A.
A = ((2, -2, -6), (-1, 2, -3), (-1, -1, 2))
E = ((1, 0, 0), (0, 1, 0), (0, 0, 1))
def step(M, s):
    return tuple(tuple(x - k*y for x, y in zip(col, M[s]))
                 for col, k in zip(M, A[s]))

N = 12
mat, word, color, children = [E], [()], [0], [[]]
index, right = {E: 0}, []
for i, p in enumerate(word):
    if len(p) == N:
        break
    row = []
    for s in range(3):
        M = step(mat[i], s)
        j = index.get(M)
        if j is None:
            j = index[M] = len(word)
            mat.append(M)
            word.append(p + (s,))
            color.append(color[i] ^ (4 >> s))
            children.append([])
            children[i].append((s, j))
        row.append(j)
    right.append(row)

L = list(map(len, word))
def read(p):
    v = 0
    for s in p:
        v = right[v][s]
    return v

# Independent sphere-size check using the amalgam growth series.
def conv(p, q):
    r = [0] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            r[i+j] += a*b
    return r
num = conv([1,1], conv([1]*4, [1]*6))
tail = conv([0,1,1,1], [0,1,1,1,1,1])
growth = []
for k in range(N+1):
    growth.append((num[k] if k < len(num) else 0)
                  + sum(tail[j]*growth[k-j] for j in range(1, min(k+1,len(tail)))))
assert growth == [L.count(k) for k in range(N+1)]
assert len(word) == 8468

inv = [read(reversed(p)) for p in word]
# An odd involution is conjugate into a dihedral factor, hence is a reflection.
refl = [bool(n % 2 and inv[i] == i) for i, n in enumerate(L)]
assert all(color[i] in (1,2,4) for i in range(len(word)) if refl[i])
control = read((0,1,0,1,2))
assert color[control] == 1 and not refl[control]

# Strong exchange: deleting each position gives all downward reflection
# neighbors, including drops greater than one. Evaluate even nonreduced deletions.
down = [tuple(read(p[:j] + p[j+1:]) for j in range(len(p))) for p in word]
assert all(len(set(ds)) == L[v] and all(L[u] < L[v] for u in ds)
           and ((0 in ds) == refl[v]) for v, ds in enumerate(down))

def degrees(V):
    d = {v: L[v] for v in V}
    for v in V:
        for u in down[v]:
            d[u] += 1
    return d

zero, marked, detectors, closest = Counter(), Counter(), Counter(), Counter()
color_pairs, color_tops, hist111 = Counter(), Counter(), Counter()
best = {}
def visit(w, V):
    n = L[w]
    star = [v for v in V if refl[v]]
    assert len(star) >= n
    if len(star) == n:
        zero[n] += 1
        ranks = [0]*(n+1)
        for v in V:
            ranks[L[v]] += 1
        S = 2*sum(k*r for k,r in enumerate(ranks)) - n*len(V)
        assert S >= 0 and ((S == 0) == (ranks == ranks[::-1]))
        if S > 0:
            marked[n] += 1
            d = degrees(V)
            assert d[0] == n and min(d.values()) >= n and sum(d.values())-n*len(V) == S
            det = [v for v in star if d[v] > n]
            cs = Counter(color[v] for v in V if d[v] > n and not refl[v])
            color_pairs.update(cs)
            color_tops.update(cs.keys())
            k = len(det)
            detectors[k] += 1
            closest[min((L[v] for v in det), default=None)] += 1
            if 7 in cs:
                hist111[k] += 1
            for tag in (["all", "111"] if 7 in cs else ["all"]):
                key = (k, n, word[w], w)
                if tag not in best or key < best[tag]:
                    best[tag] = key
    for s, child in children[w]:
        visit(child, V.union(right[v][s] for v in V))
visit(0, {0})

def label(v):
    return ''.join('abc'[s] for s in word[v]) or 'e'
print("length / total tops / q(e)=0 / q(e)=0 and S>0")
for n in range(N+1):
    print(n, growth[n], zero[n], marked[n])
print("totals", sum(growth), sum(zero.values()), sum(marked.values()))
print("positive reflection count -> tops", sorted(detectors.items()))
print("shortest detector length -> tops (None means failure)", dict(closest))
print("color (abc) / positive nonreflection (w,v) pairs / distinct qualifying tops")
for c in range(8):
    print(format(c,'03b'), color_pairs[c], color_tops[c])
print("among tops with positive 111: positive reflection count -> tops", sorted(hist111.items()))

def mul(M, B):
    return tuple(tuple(M[0][i]*b[0] + M[1][i]*b[1] + M[2][i]*b[2]
                       for i in range(3)) for b in B)

for tag, (_, n, p, w) in best.items():
    V = {0}
    for s in p:
        V |= {right[v][s] for v in V}
    d = degrees(V)
    star = sorted(v for v in V if refl[v])
    positive = sorted(v for v in V if d[v] > n and (tag != "111" or color[v] == 7))
    z = next((v for v in positive if not refl[v]), positive[0])
    # Independent star calculation from (u v^-1)^2=e at odd rank gap.
    def neighbors(v):
        return sorted(u for u in V if (L[u]-L[v]) % 2 and
                      mul(mat[u],mat[inv[v]]) == mul(mat[v],mat[inv[u]]))
    assert neighbors(0) == star
    for v in star + [z]:
        assert len(neighbors(v)) == d[v]
    print("minimum-detector example", tag, "w", label(w), "length", n,
          "ranks", [sum(L[v] == k for v in V) for k in range(n+1)],
          "S", sum(d.values()) - n*len(V))
    print("complete e-star (reflection, defect)", [(label(v),d[v]-n) for v in star])
    print("positive z", label(z), "color", format(color[z],'03b'),
          "degree", d[z], "defect", d[z]-n,
          "complete neighbors", [label(u) for u in neighbors(z)])
```
