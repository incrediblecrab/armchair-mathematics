```python
from itertools import combinations, permutations
from functools import cache
from collections import defaultdict, Counter
from math import comb, prod
import numpy as np

@cache
def comps(k, r):
    if r == 1:
        return ((k,),)
    return tuple((i,) + a for i in range(k + 1) for a in comps(k - i, r - 1))

@cache
def margins(n, r, positive):
    return np.array(comps(n - r if positive else n, r), dtype=np.int64) + int(positive)

@cache
def sums(n, r, positive):
    x = margins(n, r, positive)
    y = np.zeros((len(x), 1 << r), dtype=np.int64)
    for a in range(1, 1 << r):
        b = a & -a
        y[:, a] = y[:, a ^ b] + x[:, b.bit_length() - 1]
    return y

@cache
def weights(n, r, k):
    x = margins(n, r, True)
    a = margins(k, r, False)
    table = np.array([[comb(i + j - 1, j) if i else int(j == 0)
                       for j in range(k + 1)] for i in range(n + 1)], dtype=np.int64)
    w = np.ones((len(x), len(a)), dtype=np.int64)
    for j in range(r):
        w *= table[x[:, j, None], a[None, :, j]]
    assert np.all(w.sum(axis=1) == comb(n + k - 1, k))
    return w

def unions(rows):
    out = [0] * (1 << len(rows))
    for a in range(1, len(out)):
        b = a & -a
        out[a] = out[a ^ b] | rows[b.bit_length() - 1]
    return out

def connected(a, b, nr, nc):
    if not a or not b:
        return (a.bit_count() + b.bit_count()) == 1
    x = a & -a
    while True:
        y = nr[x] & b
        z = x | (nc[y] & a)
        if z == x:
            return x == a and y == b
        x = z

def chordal(rows, cols, nr, nc):
    r, c = len(rows), len(cols)
    for h in range(3, min(r, c) + 1):
        for ii in combinations(range(r), h):
            a = sum(1 << i for i in ii)
            eligible = [j for j in range(c) if (cols[j] & a).bit_count() == 2]
            for jj in combinations(eligible, h):
                b = sum(1 << j for j in jj)
                if (all((rows[i] & b).bit_count() == 2 for i in ii)
                        and connected(a, b, nr, nc)):
                    return False
    return True

@cache
def relabels(c):
    return tuple(tuple(sum(1 << p[j] for j in range(c) if a >> j & 1)
                       for a in range(1 << c)) for p in permutations(range(c)))

def cores(r, c):
    full, whole = (1 << r) - 1, (1 << c) - 1
    seen = set()
    for rows in combinations(range(1, whole + 1), r):
        if rows in seen:
            continue
        seen.update(tuple(sorted(p[a] for a in rows)) for p in relabels(c))
        cols = tuple(sum(1 << i for i in range(r) if rows[i] >> j & 1)
                     for j in range(c))
        if 0 in cols or len(set(cols)) != c:
            continue
        nr, nc = unions(rows), unions(cols)
        if not connected(full, whole, nr, nc) or not chordal(rows, cols, nr, nc):
            continue
        # A non-coordinate Hall facet has exactly two connected tight blocks.
        cuts = tuple((a, nr[a]) for a in range(1, full) if nr[a] != whole
                     and connected(a, nr[a], nr, nc)
                     and connected(full ^ a, whole ^ nr[a], nr, nc))
        ar = [i for i in range(r) if not connected(full ^ (1 << i), whole, nr, nc)]
        ac = [j for j in range(c) if not connected(full, whole ^ (1 << j), nr, nc)]
        yield rows, nr, cuts, ar, ac

def surviving(n, r, c, cuts, ar, ac):
    m, q = margins(n, r, True), margins(n, c, True)
    mr = np.where((m[:, ar] >= 2).all(axis=1))[0]
    qc = np.where((q[:, ac] >= 2).all(axis=1))[0]
    left = sums(n, r, True)[:, [a for a, b in cuts]] + 1
    right = sums(n, c, True)[:, [b for a, b in cuts]]
    groups = defaultdict(list)
    for j in qc:
        groups[right[j].tobytes()].append(j)
    pairs = [(i, j) for i in mr for j in groups.get(left[i].tobytes(), ())]
    if not pairs:
        return (), ()
    I, J = np.array(pairs, dtype=np.int64).T
    unequal = np.minimum(m[I].min(1), q[J].min(1)) < np.maximum(m[I].max(1), q[J].max(1))
    return I[unequal], J[unequal]

def allowed(k, r, c, nr):
    A, B = sums(k, r, False), sums(k, c, False)
    F = np.ones((len(A), len(B)), dtype=bool)
    for a in range(1, (1 << r) - 1):
        b = nr[a]
        if b != (1 << c) - 1:
            F &= A[:, a, None] <= B[None, :, b]
    return F.astype(np.int64)

def evaluate(n, r, c, I, J, fs):
    s, d1 = n - 1, 2*n - 1
    L = [np.ones(len(I), dtype=np.int64)]
    gamma = [L[0]]
    ui, ix = np.unique(I, return_inverse=True)
    uj, jx = np.unique(J, return_inverse=True)
    for k in range(1, s // 2 + 1):
        A, B = weights(n, r, k)[ui], weights(n, c, k)[uj]
        if len(ui)*len(B[0]) <= len(uj)*len(A[0]):
            C = A @ fs[k]
            lk = np.einsum('ij,ij->i', C[ix], B[jx])
        else:
            C = B @ fs[k].T
            lk = np.einsum('ij,ij->i', A[ix], C[jx])
        assert np.all((lk > 0) & (lk <= comb(n + k - 1, k)**2))
        L.append(lk)
        h = sum((-1)**j * comb(d1, j) * L[k-j] for j in range(k+1))
        gamma.append(h - sum(comb(s-2*j, k-j)*gamma[j] for j in range(k)))
    return np.stack(L, axis=1), np.stack(gamma, axis=1)

stats, shape_counts, witnesses, negatives = {}, {}, {}, []
for n in range(5, 13):
    p = (n-1)//2 + 1
    stats[n] = [0, np.full(p, 10**12), np.full(p, -10**12), np.zeros(p, dtype=np.int64)]
for r in range(2, 6):
    for c in range(r, 6):
        if c > (1 << r) - 1:
            continue
        allcores = goodcores = instances = 0
        for rows, nr, cuts, ar, ac in cores(r, c):
            allcores += 1
            fs = {}
            has = False
            for n in range(5, 13):
                I, J = surviving(n, r, c, cuts, ar, ac)
                if not len(I):
                    continue
                has = True
                instances += len(I)
                for k in range(1, (n-1)//2 + 1):
                    if k not in fs:
                        fs[k] = allowed(k, r, c, nr)
                L, G = evaluate(n, r, c, I, J, fs)
                st = stats[n]
                st[0] += len(I)
                st[1] = np.minimum(st[1], G.min(axis=0))
                st[2] = np.maximum(st[2], G.max(axis=0))
                st[3] += (G == 0).sum(axis=0)
                def record(i):
                    return (n, rows, tuple(map(int, margins(n, r, True)[I[i]])),
                            tuple(map(int, margins(n, c, True)[J[i]])),
                            cuts, tuple(map(int, L[i])), tuple(map(int, G[i])))
                for i in np.flatnonzero(G.min(axis=1) < 0)[:3]:
                    if len(negatives) < 10:
                        negatives.append(record(i))
                if r == c == 5 and n in (5, 8, 12):
                    i = int(np.lexsort((-G[:,1], G[:,-1]))[0])
                    key = (int(G[i,-1]), -int(G[i,1]))
                    if n not in witnesses or key < witnesses[n][0]:
                        witnesses[n] = key, record(i)
            goodcores += has
        shape_counts[r,c] = allcores, goodcores, instances
        print("shape", (r,c), "cores, contributing cores, assignments:", shape_counts[r,c], flush=True)

print("Counts use one core per row/column permutation orbit, r<=c; assignments on the chosen core are not quotiented by automorphisms. Globally uniform multiplicities excluded.")
for n, (count, lo, hi, zeros) in stats.items():
    print("n, count, componentwise min/max, zero counts:", n, count, lo.tolist(), hi.tolist(), zeros.tolist())
print("Negative examples:", negatives)
print("5x5 witnesses (n, row masks, m, q, facet mask pairs, initial L, gamma):")
for n in sorted(witnesses):
    print(witnesses[n][1])
```
