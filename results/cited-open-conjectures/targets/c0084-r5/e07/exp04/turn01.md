```python
from collections import Counter
import numpy as np

# E6: 1-3-4-5-6, with 2 attached to 4. A group element is identified by w*rho.
A = 2 * np.eye(6, dtype=np.int32)
for i, j in [(1,3), (3,4), (4,5), (5,6), (2,4)]:
    A[i-1,j-1] = A[j-1,i-1] = -1
adj = [np.flatnonzero(A[i] == -1).tolist() for i in range(6)]
rho = (1,) * 6
pts, idx, length, parent, gen, rows = [rho], {rho: 0}, [0], [-1], [-1], []
for u, p in enumerate(pts):
    row = []
    for i in range(6):
        v = list(p)
        v[i] = -p[i]
        for j in adj[i]:
            v[j] += p[i]
        v = tuple(v)
        if v not in idx:
            idx[v] = len(pts)
            pts.append(v)
            length.append(length[u] + 1)
            parent.append(u)
            gen.append(i)
        row.append(idx[v])
    rows.append(row)
assert len(pts) == 51840 and max(length) == 36
L = np.array(length)
S = np.array(rows, dtype=np.int32).T.copy()
ids = np.arange(len(pts), dtype=np.int32)
down = np.where(L[S] < L, S, ids)

def reduced(u):
    r = []
    while u:
        r.append(gen[u])
        u = parent[u]
    return r

def word(u):
    return ''.join(str(i+1) for i in reduced(u)) or 'e'

def act(digits, u=0):
    for d in reversed(digits):
        u = int(S[int(d)-1, u])
    return u

# Subword/lifting test: strip a left descent from the lower element whenever possible.
def below(targets, w):
    v = np.asarray(targets)
    for i in reduced(w):
        v = down[i, v]
    return v == 0

x = act("16242")  # longest in A1 x A1 x A2
a, b, z = act("3", x), act("5", x), act("35", x)
seed = act("4163541635", x)
assert [length[u] for u in (x,a,b,z)] == [5,6,6,7]

# Exactly the elements admitting a reduced expression ending in w0(K).
tops, M = [x], {x}
for u in tops:
    for v in rows[u]:
        if length[v] > length[u] and v not in M:
            M.add(v)
            tops.append(v)
assert len(M) == 2160 and {a,b,z,seed} <= M

# Generate the positive roots in simple-root coordinates by simple reflections.
roots = [tuple(int(k == i) for k in range(6)) for i in range(6)]
seen = set(roots)
for c in roots:
    for i in range(6):
        h = list(c)
        h[i] = -c[i] + sum(c[j] for j in adj[i])
        h = tuple(h)
        if min(h) >= 0 and h not in seen:
            seen.add(h)
            roots.append(h)
roots.sort()
C = np.array(roots, dtype=np.int32)
assert len(C) == 36
AC = C @ A
def products(u):
    p = np.array(pts[u], dtype=np.int32)
    images = p - (C @ p)[:, None] * AC
    ans = np.array([idx[tuple(v)] for v in images], dtype=np.int32)
    assert len(set(ans)) == 36
    return ans

four = [x,a,b,z]
prod4 = np.array([products(u) for u in four])
def degrees4(w):
    return tuple(map(int, below(prod4, w).sum(axis=1)))

print("seed: input prefix 4163541635, x=16242; length, degrees at x,3x,5x,35x:",
      length[seed], degrees4(seed))
stage = Counter()
mid_defects = Counter()
zdef_when_three_zero = Counter()
passing, examples = [], {}
for w in tops:
    if not below(z,w):
        continue
    stage['above z'] += 1
    dx, da, db, dz = degrees4(w)
    l = length[w]
    assert min(dx,da,db,dz) >= l
    if dx != l:
        continue
    stage['zero base'] += 1
    if da == db == l:
        stage['three zero'] += 1
        zdef_when_three_zero[dz-l] += 1
    if dz <= l:
        continue
    stage['zero base, positive z'] += 1
    key = (da-l, db-l)
    mid_defects[key] += 1
    examples.setdefault(key, w)
    if key == (0,0):
        passing.append(w)
print("filter counts:", dict(stage), "four-test passes:", len(passing))
print("intermediate defect pairs when q(x)=0<q(z):", sorted(mid_defects.items()))
print("z defects when base and intermediates all zero:", sorted(zdef_when_three_zero.items()))
for key, w in sorted(examples.items()):
    print("first example for", key, "w =", word(w), "length", length[w], "degrees", degrees4(w))

# Check actual products, not their raised coset representatives.
up = [(c, int(v)) for c,v in zip(roots,prod4[0]) if length[v] > length[x] and v in M]
survivors = Counter()
sample = {}
for w in passing:
    data = [(c,v,int(below(products(v),w).sum())) for c,v in up if below(v,w)]
    npos = sum(d > length[w] for c,v,d in data)
    survivors[npos] += 1
    sample.setdefault(npos, (w,data))
print("positive eligible neighbor counts among passing tops:", sorted(survivors.items()))

# Independent full downset by forward subword expansion for concrete certificates.
def ideal(w):
    mask = np.zeros(len(pts), dtype=bool)
    mask[0] = True
    for i in reversed(reduced(w)):
        mask |= mask[S[i]]
    return mask

for w in {seed, *examples.values(), *(w for w,_ in sample.values())}:
    I = ideal(w)
    assert I[four].all() and tuple(I[prod4].sum(axis=1)) == degrees4(w)
for npos,(w,data) in sorted(sample.items()):
    I = ideal(w)
    assert data == [(c,v,int(I[products(v)].sum())) for c,v in up if I[v]]
    print("certificate: positive eligible count", npos, "w", word(w),
          "length", length[w], "degrees", degrees4(w), "|I_w|", int(I.sum()))
    print("all eligible upward products below w (left root, reduced product, degree):",
          [(c,word(v),d) for c,v,d in data])
```
