```python
from itertools import combinations
from collections import Counter
import math
import numpy as np
from sympy import Matrix

def word(i):
    return np.array([(i >> j) & 1 for j in range(6)], dtype=np.int64)

B = np.column_stack([word(i) for i in (5, 10, 48, 3, 22, 25)])
Bi = Matrix(B).inv()
def lattice_coords(X):
    C = Bi * Matrix(X)
    assert all(x.q == 1 for x in C)
    return np.array(C.tolist(), dtype=np.int64)

perm = [[i ^ s for i in range(4)] + ([5, 4] if s & 2 else [4, 5])
        for s in range(4)]
A = [lattice_coords(B[p, :]) for p in perm]
bits = np.array([word(i) for i in range(64)])
p2 = 2 ** np.arange(6)
p4 = 4 ** np.arange(6)
digits = (np.arange(4096)[:, None] // p4) % 4
act2 = [((bits @ a.T) % 2) @ p2 for a in A]
act4 = [((digits @ a.T) % 4) @ p4 for a in A]
even = (2 * bits) @ p4
parity = (digits % 2) @ p2

def subspaces():
    spaces = [(0,)]
    for j in range(6):
        old = spaces[:]
        for W in old:
            remaining = set(range(1 << j))
            while remaining:
                a = min(remaining)
                C = [a ^ w for w in W]
                remaining.difference_update(C)
                spaces.append(tuple(sorted(W + tuple((1 << j) + x for x in C))))
    return spaces

allW = subspaces()
assert len(allW) == len(set(allW)) == 2825
invW = [W for W in allW if all(all(int(f[w]) in W for w in W) for f in act2[1:3])]
print("invariant subspaces by index:", sorted(Counter(map(len, invW)).items()), flush=True)

# Enumerate all supporting hyperplanes spanned by d input points using
# integer exterior products. Each output row represents n.x <= b.
def facets(V):
    V = np.unique(V, axis=0)
    d = V.shape[1]
    if d == 1:
        return np.array([[1, V.max()], [-1, -V.min()]])
    ids = np.array(list(combinations(range(len(V)), d)))
    X = V[ids]
    D = X[:, 1:] - X[:, :1]
    prev = {(): np.ones(len(ids), dtype=np.int64)}
    for k in range(1, d):
        nxt = {}
        for J in combinations(range(d), k):
            nxt[J] = sum((-1)**(k-1+j) * D[:, k-1, col] * prev[J[:j]+J[j+1:]]
                         for j, col in enumerate(J))
        prev = nxt
    N = np.column_stack([(-1)**j * prev[tuple(i for i in range(d) if i != j)]
                         for j in range(d)])
    b = (N * X[:, 0]).sum(axis=1)
    delta = N @ V.T - b[:, None]
    hi, lo = delta.max(axis=1), delta.min(axis=1)
    keep, flip = (hi == 0) & (lo < 0), (lo == 0) & (hi > 0)
    F = np.column_stack([N, b])
    F = np.vstack([F[keep], -F[flip]])
    return np.unique(F // np.gcd.reduce(np.abs(F), axis=1)[:, None], axis=0)

# Extend integer prefixes using exact intervals from the successive projections.
def grid(projections, k):
    X = np.empty((1, 0), dtype=np.int64)
    for F in projections:
        lo = np.full(len(X), -10**8, dtype=np.int64)
        hi = -lo
        for row in F:
            a = row[-2]
            rhs = k * row[-1] - X @ row[:-2]
            if a > 0:
                hi = np.minimum(hi, rhs // a)
            elif a < 0:
                lo = np.maximum(lo, -(rhs // (-a)))
            else:
                assert np.all(rhs >= 0)
        assert np.all(lo > -10**8) and np.all(hi < 10**8)
        lengths = np.maximum(0, hi-lo+1)
        ends = lengths.cumsum()
        I = np.repeat(np.arange(len(X)), lengths)
        val = lo[I] + np.arange(len(I)) - (ends-lengths)[I]
        X = np.column_stack([X[I], val])
    return X

det3 = np.array([[1,-7,21,-35], [1,-3,1,5], [1,-1,-3,3], [1,-1,-3,3]])
lam = np.array([1,1,-1,-1])

def count(PJ, q):
    N = np.zeros((4,4,q**6), dtype=np.int64)
    for m in range(4):
        X = grid(PJ, q*m)
        ids = (X % q) @ (q ** np.arange(6))
        for s in range(4):
            keep = np.all(X @ A[s].T == X, axis=1) if s else slice(None)
            N[m,s] = np.bincount(ids[keep], minlength=q**6)
    return N, (N * det3[:, ::-1].T[:, :, None]).sum(axis=0)

def mask(xs):
    return sum(1 << int(x) for x in xs)

def face_tables(V, PJ):
    F = PJ[-1]
    vertex_masks = [mask(np.flatnonzero(col)) for col in
                    (V @ F[:,:-1].T == F[:,-1]).T]
    faces = {(1 << len(V))-1}
    for H in vertex_masks:
        faces |= {U & H for U in faces if (U & H).bit_count() >= 3}
    lookup = {tuple(x): i for i,x in enumerate(V)}
    vmaps = [[lookup[tuple(x)] for x in V @ a.T] for a in A]
    X = grid(PJ, 2)
    ids = (X % 2) @ p2
    on = X @ F[:,:-1].T == 2*F[:,-1]
    fixed = [np.all(X @ a.T == X, axis=1) for a in A]
    tables = []
    remaining = set(faces)
    while remaining:
        U = min(remaining)
        I = [i for i in range(len(V)) if (U >> i) & 1]
        images = [mask(f[i] for i in I) for f in vmaps]
        remaining.difference_update(images)
        D = V[I] - V[I[0]]
        v = D[1]
        if not np.any(D[:,:,None]*v[None,None,:] != D[:,None,:]*v[None,:,None]):
            continue
        st = [s for s in range(4) if images[s] == U]
        H = [j for j,h in enumerate(vertex_masks) if U & h == U]
        ok = on[:,H].all(axis=1) & np.logical_and.reduce([fixed[s] for s in st])
        tables.append((U, tuple(st), mask(np.unique(ids[ok]))))
    return tables

def extensions(W):
    Wi = set(W)
    K = even[list(W)]
    eligible = np.array([int(p) in Wi for p in parity])
    for s in (1,2):
        delta = (digits[act4[s]] - digits) % 4
        eligible &= (delta % 2 == 0).all(axis=1)
        eligible &= np.isin((delta // 2) @ p2, W)
    eligible[K] = False
    for a in np.flatnonzero(eligible):
        if not eligible[a]:
            continue
        coset = ((digits[K] + digits[a]) % 4) @ p4
        eligible[coset] = False
        yield tuple(sorted(np.r_[K,coset].tolist()))

for sign in (1, -1):
    seeds = [word(i) for i in (0,3,5,15,22)] + [word(22) + sign*word(3)]
    ambient = np.unique(np.array([v[p] for v in seeds for p in perm]), axis=0)
    V = lattice_coords(ambient.T).T
    PJ = [facets(V[:,:d]) for d in range(1,7)]
    tables = face_tables(V,PJ)
    requirements = set(t for _,_,t in tables)
    N,C = count(PJ,2)
    w = lam @ C
    print("sign",sign, "points/facets/required face orbits",len(V),len(PJ[-1]),len(tables),
          "base counts",N[:,:,0].tolist(),"phi3",C[:,0].tolist(), flush=True)
    assert C[:,0].tolist() == [7,-7,3,1] and w[0] == -4
    print("face tables not met by base (rep mask, stabilizer, coset IDs):",
          [(u,st,[i for i in range(64) if t >> i & 1]) for u,st,t in tables if not t&1])
    print("w by coset ID:", w.tolist())
    passed = []
    for W in invW:
        value = int(w[list(W)].sum())
        assert value % 4 == 0
        if all(mask(W) & t for t in requirements):
            passed.append((value//4,W))
    if not passed:
        print("No passing half-lattice", flush=True)
        continue
    best = min(v for v,W in passed)
    minimizers = [W for v,W in passed if v == best]
    print("half passing by index",sorted(Counter(len(W) for v,W in passed).items()),
          "minimum",best,"minimizing W",minimizers, flush=True)
    if best < 0:
        print("NEGATIVE HALF", sign, minimizers[0], flush=True)
        continue
    Ns,Cs = count(PJ,4)
    assert np.array_equal(Ns[:,:,even],N)
    ws = lam @ Cs
    seen = set()
    for W in minimizers:
        seen.update(extensions(W))
    result = []
    for T in seen:
        val = int(ws[list(T)].sum())
        assert val % 4 == 0
        result.append((val//4,T))
    if result:
        mv,T = min(result)
        print("index-two extensions including ones inside half:",len(result),
              "outside half:",sum(any(parity[i] for i in S) for v,S in result),
              "multiplicity histogram",sorted(Counter(v for v,S in result).items()),
              "one minimum (value, residues, fixed counts, phi3):",mv,T,
              Ns[:,:,list(T)].sum(axis=2).tolist(),Cs[:,list(T)].sum(axis=1).tolist(),
              flush=True)
```
