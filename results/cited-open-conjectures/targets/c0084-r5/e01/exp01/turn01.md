```python
import numpy as np
from collections import defaultdict

# Bourbaki numbering: 1-3-4-5-6-7-8, with 2 attached to 4.
# J = {2,...,8}; omega_1 = 2e_8. Roots use simple-root coefficients;
# orbit points use Dynkin labels, so omega_1 starts at (1,0,...,0).
I = np.eye(8, dtype=np.int64)
A = 2 * I
for i, j in [(1,3),(3,4),(2,4),(4,5),(5,6),(6,7),(7,8)]:
    A[i-1,j-1] = A[j-1,i-1] = -1

roots = list(map(tuple, I))
seen = set(roots)
for r in roots:
    a = np.array(r)
    for i, h in enumerate(A @ a):
        s = list(r)
        s[i] -= h
        s = tuple(s)
        if s not in seen:
            roots.append(s)
            seen.add(s)
positive = sorted(r for r in roots if min(r) >= 0)
assert len(positive) == 120 and len(roots) == 240
R = np.array(positive + [tuple(-a for a in r) for r in positive])
rid = {tuple(r): i for i, r in enumerate(R)}
simple = np.array([rid[tuple(r)] for r in I])
# rt[t,h] indexes s_{R[t]}(R[h]), for each distinct reflection label t.
rt = np.array([[rid[tuple(s)] for s in R - ((R @ A @ r)[:,None] * r)]
               for r in R[:120]])
sr = rt[simple]

# Construct the longest parabolic element by left ascents.
rho = np.ones(8, dtype=np.int64)
wj = ()
perm = np.arange(240)
while any(rho[1:] > 0):
    i = next(i for i in range(1,8) if rho[i] > 0)
    rho -= rho[i] * A[i]
    perm = sr[i,perm]
    wj = (i+1,) + wj
assert len(wj) == np.count_nonzero(perm[:120] >= 120) == 42

# BFS gives a reduced word for each minimal lift. In parallel, store
# the images of all eight simple roots under the actual maximal lift.
points = [tuple(I[0])]
index = {points[0]: 0}
word, parent, gen, images = [()], [-1], [-1], [perm[simple]]
for p, point in enumerate(points):
    v = np.array(point)
    for i in range(8):
        y = tuple(v - v[i] * A[i])
        if y in index:
            continue
        assert v[i] > 0
        index[y] = len(points)
        points.append(y)
        word.append((i+1,) + word[p])
        parent.append(p)
        gen.append(i)
        images.append(sr[i,images[p]])
V, M = np.array(points), np.array(images)
L = np.array(list(map(len, word)))
n = len(V)
assert n == 2160 and L.max() == 78 and np.all(M[:,1:] >= 120)

dest = np.empty((n,120), dtype=np.int32)
eligible = np.empty((n,120), dtype=bool)
for t, r in enumerate(R[:120]):
    reflected = V - (V @ r)[:,None] * (A @ r)
    d = np.array([index[tuple(y)] for y in reflected])
    dest[:,t] = d
    tm = rt[t,M]
    same_lift = np.all(tm == M[d], axis=1)
    assert np.array_equal(same_lift, np.all(tm[:,1:] >= 120, axis=1))
    eligible[:,t] = same_lift & (L[d] > L)
assert np.all((dest == np.arange(n)[:,None]).sum(axis=1) == 42)

# below[v,x]: the coset of x occurs as a subword of the minimal word for v.
# Cross-check every row using all projected reflection steps of rank one.
below = np.zeros((n,n), dtype=bool)
below[0,0] = True
for v in range(1,n):
    p, i = parent[v], gen[v]
    below[v] = below[p] | below[p,dest[:,simple[i]]]
    covers = dest[v,L[dest[v]] == L[v]-1]
    check = below[covers].any(axis=0)
    check[v] = True
    assert np.array_equal(check, below[v])

totals = defaultdict(lambda: np.zeros(6, dtype=np.int64))
best = None
print("k, word for w0*w, bases x<=w, positive bases, zero bases with positive above,"
      " such bases detected by eligible neighbor, missed, max defect")
for k, expected in zip(range(2,9), [1,1,2,2,3,4,5]):
    tops = np.flatnonzero(L + 42 == 120-k)
    assert len(tops) == expected
    for w in tops:
        inside = below[w]
        b = (~inside[dest]).sum(axis=1)
        assert b[w] == k and np.all(b[inside] <= k)
        pos = inside & (b < k)
        needs = inside & (b == k) & below[pos].any(axis=0)
        detected = (eligible & pos[dest]).any(axis=1)
        missed = np.flatnonzero(needs & ~detected)
        opposite = index[tuple(-V[w])]
        assert L[opposite] == k
        counts = [1, inside.sum(), pos.sum(), needs.sum(),
                  (needs & detected).sum(), len(missed)]
        totals[k] += counts
        print(k, ''.join(map(str,word[opposite])), *map(int,counts[1:]),
              int(k-b[inside].min()), flush=True)
        for x in missed:
            labels = np.flatnonzero(eligible[x] & inside[dest[x]])
            zs = np.flatnonzero(pos & below[:,x])
            z = min(zs, key=lambda a: (L[a], a))
            score = (len(labels), k, int(L[z]-L[x]), int(x), int(w))
            if best is None or score < best[0]:
                best = (score, k, w, x, z, labels, b.copy())

print("by k: tops, bases, positive, need neighbor, detected, missed")
for k, row in sorted(totals.items()):
    print(k, *map(int,row))
print("total", *map(int,sum(totals.values())))

if best is not None:
    _, k, w, x, z, labels, b = best
    def compact(seq):
        return ''.join(map(str,seq))
    def embedding(a, v):
        # Positions of a reduced subword equal to the minimal lift of a.
        selected = []
        for j, s in enumerate(word[v], 1):
            u = dest[a,simple[s-1]]
            if L[u] < L[a]:
                selected.append(j)
                a = u
        assert a == 0
        return selected
    print("CERTIFICATE; all words read as products from left to right; k =", k)
    print("common maximal-lift suffix w0(J):", compact(wj))
    for name, a in [('x',x),('w',w),('z',z)]:
        print(name, "maximal word", compact(word[a]+wj), "length", 42+L[a],
              "weight", V[a].tolist(), "b", b[a], "q", k-b[a],
              "excluded label IDs (0-based):", np.flatnonzero(~below[w,dest[a]]).tolist())
    print("minimal subword positions (1-based), x in z:", embedding(x,z),
          "z in w:", embedding(z,w))
    print("positive root labels indexed 0..119 in lexicographic order of Bourbaki coefficients")
    print("ALL eligible upward neighbors inside: count", len(labels))
    for t in labels:
        y = dest[x,t]
        excl = np.flatnonzero(~below[w,dest[y]])
        print("label", int(t), "root", R[t].tolist(), "neighbor minimal word",
              compact(word[y]), "b", int(b[y]), "excluded IDs", excl.tolist())
else:
    print("NULL: every zero-defect base with a positive witness above has a positive actual maximal-lift neighbor.")
```
