```python
import numpy as np
from sympy import Matrix
from collections import Counter

I = np.eye(8, dtype=np.int64)
A = 2 * I
for i, j in [(0,1),(1,2),(2,3),(3,4),(4,5),(5,6),(2,7)]:
    A[i,j] = A[j,i] = -1
F = np.array(Matrix(A.tolist()).inv().tolist(), dtype=np.int64)
assert np.array_equal(A @ F, I)
p, q = 2, 5
J = [0,1,3,4,6,7]
f, g, rho = F[:,p], F[:,q], F.sum(axis=1)

seen = set(map(tuple, I))
todo = list(seen)
while todo:
    v = np.array(todo.pop())
    h = A @ v
    for i in np.flatnonzero(h < 0):
        z = v.copy()
        z[i] -= h[i]
        k = tuple(z)
        if k not in seen:
            seen.add(k)
            todo.append(k)
R = np.array(sorted(seen, key=lambda r: (sum(r), r)))
P = R @ A
ht = R.sum(axis=1)
assert len(R) == 120 and np.all((P*R).sum(axis=1) == 2)

def strip(h):
    h = h.copy()
    word = []
    while (neg := np.flatnonzero(h < 0)).size:
        i = int(neg[0])
        word.append(i)
        h -= h[i] * A[:,i]
        assert len(word) <= 120
    return tuple(word), h

def matrix(word):
    M = I.copy()
    for i in word:
        M -= M[:,i,None] * A[i]
    return M

def wordof(M):
    word, end = strip(A @ M @ rho)
    assert np.all(end == 1) and np.array_equal(matrix(word), M)
    return word

def below(word, H):
    # Left lifting test: rows are Dynkin labels of the lower elements' images of rho.
    H = H.copy()
    for i in word:
        H -= np.minimum(H[:,i], 0)[:,None] * A[i]
    return np.all(H == 1, axis=1)

def refl(t, M):
    return M - np.outer(R[t], P[t] @ M)

def images(M):
    v, z = M @ f, M @ g
    U = v - (P @ v)[:,None]*R
    V = z - (P @ z)[:,None]*R
    inside = np.any(U != f, axis=1) & np.any(V != g, axis=1)
    return U, V, inside

af = f - R[:,p,None]*R
ag = g - R[:,q,None]*R
homef = {tuple(af[t]): t for t in range(120) if R[t,p]}
homeg = {tuple(ag[t]): t for t in range(120) if R[t,q]}
def homes(v, z):
    return homef.get(tuple(v), -1), homeg.get(tuple(z), -1)

def transporter(i, j):
    word, end = strip(A @ (af[i] + ag[j]))
    if not np.array_equal(end, A @ (f+g)):
        return None
    M = matrix(word)
    if not (np.array_equal(M @ f, af[i]) and np.array_equal(M @ g, ag[j])):
        return None
    assert np.all(M[:,J].sum(axis=0) > 0)
    return word, M

zero, collisions = {}, {}
for i in homef.values():
    for j in homeg.values():
        m, n = R[i,p], R[j,q]
        if (P[i] @ R[j])*m*n != R[i,q]*m + R[j,p]*n:
            continue
        entry = transporter(i, j)
        assert entry is not None
        if i == j:
            collisions[i] = entry
        else:
            zero[i,j] = entry

ids = list(collisions)
BH = np.array([A @ collisions[t][1] @ rho for t in ids])
w = -matrix((p,q))
ww = wordof(w)
assert len(ww) == 118
print("roots, moving-3, moving-6, ordered distinct feasible, collisions:",
      len(R), len(homef), len(homeg), len(zero), len(collisions))

records = {}
hist = Counter()
directhist = Counter()
total_comparisons = nonadj_matches = 0
for key, (word, M) in sorted(zero.items(), key=lambda item: len(item[1][0])):
    matched = [t for t, ok in zip(ids, below(word, BH)) if ok]
    U, V, inside = images(M)
    assert set(np.flatnonzero(~inside)) == set(key)
    down = R @ (A @ M @ rho) < 0
    assert down.sum() == len(word) and np.all(inside | down)
    # Heights of (s_t M)alpha_j, not just minimality of the reflected coset.
    minimal = np.all(M[:,J].sum(axis=0) - ht[:,None]*(P @ M[:,J]) > 0, axis=1)
    elig = np.flatnonzero(inside & down & minimal).tolist()
    pos, direct, inherited = [], set(), None
    for t in elig:
        i, j = homes(U[t], V[t])
        if i >= 0 and j >= 0 and i != j:
            assert (i,j) in records
            if records[i,j][4] is not None:
                inherited = records[i,j][4]
        else:
            pos.append(t)
            if i == j and i >= 0:
                direct.add(i)
    assert direct.issubset(matched)
    # Quotient Bruhat order has saturated chains of ambient covers between minima.
    # Propagate positive witnesses to distinguish "no collision" from "no witness".
    witness = (key, pos[0]) if pos else inherited
    assert not matched or witness is not None
    records[key] = (matched, elig, pos, direct, witness)
    if matched:
        hist[len(pos)] += 1
        directhist[len(direct)] += 1
        total_comparisons += len(matched)
        nonadj_matches += len(matched) - len(direct)

print("collision-matched bottoms, comparable (bottom,collision) pairs, nonadjacent pairs:",
      sum(hist.values()), total_comparisons, nonadj_matches)
print("matched bottoms by number of positive eligible neighbors:", sorted(hist.items()))
print("matched bottoms by number of directly adjacent collisions:", sorted(directhist.items()))
fullhist = Counter(len(r[2]) for r in records.values() if r[4] is not None)
print("all zero bottoms with any positive witness, by positive eligible neighbors:",
      sorted(fullhist.items()))
print("collision failures, all failures at this top:", hist[0], fullhist[0])

def digits(word):
    return ''.join(str(i+1) for i in word) or 'e'

def root(t):
    return tuple(R[t].tolist()) if t >= 0 else None

def audit(M):
    # Independently test all 120 reflected actual vertices s_t w0 M <= w
    # by the reduced-word lifting test, and cross-check the full ambient degree.
    h = -A @ M @ rho
    Y = h - (R @ h)[:,None]*P
    keep = below(ww, Y)
    _, _, inside = images(M)
    assert np.array_equal(keep, inside)
    down = R @ h < 0
    length = 120 - len(wordof(M))
    assert down.sum() == length and np.all(keep | ~down)
    i,j = homes(M @ f, M @ g)
    return (length, int(keep.sum()), root(i), root(j))

if any(r[4] is not None for r in records.values()):
    failures = [k for k,r in records.items() if not r[2] and r[4] is not None]
    pool = failures or [k for k,r in records.items() if r[0]] or [
        k for k,r in records.items() if r[4] is not None]
    k = min(pool, key=lambda k: (not bool(records[k][0]), len(records[k][2]),
                                  not bool(set(records[k][0])-records[k][3]),
                                  len(zero[k][0]), k))
    matched, elig, pos, direct, witness = records[k]
    aw, M = zero[k]
    if matched:
        t = min(set(matched)-direct or set(matched), key=lambda t: len(collisions[t][0]))
        bw, B = collisions[t]
    else:
        source, t = witness
        B = refl(t, zero[source][1])
        bw = wordof(B)
    assert below(aw, (A @ B @ rho)[None,:])[0]
    assert audit(B)[1] > 118
    print("example: x=w0*a, z=w0*b; a,b words:", digits(aw), digits(bw))
    print("rows = (actual length, ambient degree, G3 root or None, G6 root or None)")
    print("x:", audit(M), "z:", audit(B))
    print("eligible count, positive count:", len(elig), len(pos))
    for t in (elig if not pos else pos):
        print("neighbor label and row:", root(t), audit(refl(t, M)))
```
