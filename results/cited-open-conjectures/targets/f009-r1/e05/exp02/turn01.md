```python
from itertools import combinations, product
from collections import Counter
import numpy as np
import sympy as sp

def v(j):
    return [(j >> i) & 1 for i in range(6)]

perms = [[i ^ q for i in range(4)] + ([5, 4] if q & 2 else [4, 5])
         for q in range(4)]  # 1,h,g,hg
B = sp.Matrix.hstack(*(sp.Matrix(v(j)) for j in (5, 10, 48, 3, 22, 25)))
Bi = B.inv()

def integral(X):
    assert all(x.is_Integer for x in X)
    return np.array(X.tolist(), dtype=np.int64)

G = [integral(Bi * B.extract(p, range(6))) for p in perms]
def word(j):
    return integral(Bi * sp.Matrix(v(j))).ravel()

def orbit(u):
    return {tuple(map(int, A @ u)) for A in G}

seeds = (0, 3, 5, 15, 22, 48)
old = {j: orbit(word(j)) for j in seeds}
assert abs(B.det()) == 4
assert all(tuple(e) in set.union(*old.values()) for e in np.eye(6, dtype=int))
assert all(np.array_equal(G[i] @ G[j], G[i ^ j]) for i,j in product(range(4), repeat=2))

def facets(V):
    # Every facet spans a hyperplane through six affinely independent input points.
    # Compute all its signed normal minors in batches using integer Laplace expansion.
    assert np.abs(V).max() <= 4  # each 5x5 minor bounded by 5! * 8^5
    I = np.array(list(combinations(range(len(V)), 6)))
    T = V[I]
    U = T[:, 1:] - T[:, :1]
    cols = tuple(range(6))
    minors = {(): np.ones(len(T), dtype=np.int64)}
    for k in range(1, 6):
        minors = {s: sum((-1)**(k-1+j) * U[:, k-1, col] * minors[s[:j]+s[j+1:]]
                         for j, col in enumerate(s))
                  for s in combinations(cols, k)}
    N = np.column_stack([(-1)**j * minors[cols[:j]+cols[j+1:]] for j in cols])
    b = (N * T[:, 0]).sum(axis=1)
    E = N @ V.T - b[:, None]
    lo, hi = E.min(axis=1), E.max(axis=1)
    H = np.column_stack((N, b))
    H = np.vstack((H[(hi == 0) & (lo < 0)], -H[(lo == 0) & (hi > 0)]))
    H //= np.gcd.reduce(np.abs(H), axis=1)[:, None]
    return np.unique(H, axis=0)

def points(V, H, m):
    N, b = H[:, :-1], H[:, -1]
    lo, hi = m*V.min(axis=0), m*V.max(axis=0)
    optimistic = np.minimum(N*lo, N*hi)
    slack = (m*b - optimistic.sum(axis=1))[None, :]
    X = np.zeros((1, 6), dtype=np.int64)
    for j in np.argsort(hi-lo):
        XX, SS = [], []
        for a in range(lo[j], hi[j]+1):
            S = slack + (optimistic[:, j] - a*N[:, j])
            ok = np.all(S >= 0, axis=1)
            if ok.any():
                Y = X[ok].copy()
                Y[:, j] = a
                XX.append(Y)
                SS.append(S[ok])
        X, slack = np.vstack(XX), np.vstack(SS)
    return X

den = np.array([[1,1,1,1], [-7,-3,-1,-1], [21,1,-3,-3], [-35,5,3,3]])
fourier = np.array([[1,s,t,s*t] for s,t in ((1,1),(-1,1),(1,-1),(-1,-1))])

def numer(V, H):
    counts = [[1]*4]
    for m in (1,2,3):
        X = points(V, H, m)
        if m == 1:
            L = X
        counts.append([int(np.all(X @ A.T == X, axis=1).sum()) for A in G])
    tr = (den * np.array(counts)[::-1]).sum(axis=0)
    mu = fourier @ tr
    assert np.all(mu % 4 == 0)
    return counts, tuple(map(int,tr)), tuple(map(int,mu//4)), L

def mask(indices):
    return sum(1 << int(i) for i in indices)

def faces(V, H, L):
    n = len(V)
    full = (1 << n)-1
    N, b = H[:, :-1], H[:, -1]
    fm = [mask(np.flatnonzero(row)) for row in (N @ V.T == b[:, None])]
    allfaces = {full}
    for f in fm:
        allfaces |= {x & f for x in allfaces}
    lookup = {tuple(p): i for i,p in enumerate(V)}
    maps = [[lookup[tuple(p)] for p in V @ A.T] for A in G]
    minface = []
    for row in (L @ N.T == b):
        f = full
        for i in np.flatnonzero(row):
            f &= fm[i]
        minface.append(f)
    fixed = np.array([np.all(L @ A.T == L, axis=1) for A in G])
    seen, witness = set(), []
    for f in sorted(allfaces, reverse=True):
        if f in seen or f.bit_count() < 3:
            continue
        ii = [i for i in range(n) if (f >> i) & 1]
        images = [mask(p[i] for i in ii) for p in maps]
        seen.update(images)
        dif = V[ii[1:]] - V[ii[0]]
        j = np.flatnonzero(dif[0])[0]
        if np.all(dif * dif[0,j] == dif[:,j,None]*dif[0]):
            continue  # collinear, even if the input list contains redundant points
        stab = [q for q in range(4) if images[q] == f]
        for k in np.flatnonzero(np.all(fixed[stab], axis=0)):
            if (minface[k] & f) == minface[k]:
                witness.append((f, tuple(map(int,L[k]))))
                break
        else:
            return False, (f, stab)
    return True, witness

def array(S):
    return np.array(sorted(S), dtype=np.int64)

control = array(set.union(*old.values()))
cc, ct, cm, _ = numer(control, facets(control))
print("basis columns v5,v10,v48,v3,v22,v25; control:", cc, ct, cm, flush=True)
assert ct == (4,2,4,2)

records, seen = [], set()
discards = Counter()
for drop, eps, eta, w in product((5,15,48), (-1,1), (-1,1), (0,5,-5,10,-10,48,-48)):
    par = (drop,eps,eta,w)
    lift = eps*word(3) + eta*word(22) + (1 if w >= 0 else -1)*word(abs(w))
    V = array(set.union(*(S for j,S in old.items() if j != drop), orbit(lift)))
    if sp.Matrix((V[1:]-V[0]).tolist()).rank() < 6:
        discards[drop,"rank"] += 1
        continue
    H = facets(V)
    key = tuple(map(tuple,H))
    if key in seen:
        discards[drop,"duplicate"] += 1
        continue
    seen.add(key)
    counts, tr, mu, L = numer(V,H)
    ok, cert = faces(V,H,L)
    D,x,y,z = tr
    slack = D-y-abs(x-z)
    assert slack == 4*min(mu[2:])
    records.append(dict(par=par, counts=counts, tr=tr, mu=mu, ok=ok, cert=cert,
                        split=(x!=z), slack=slack, V=V.tolist()))

def show(r):
    print("par(drop,eps,eta,signed word w)",r["par"],"counts",r["counts"],
          "tr",r["tr"],"mu",r["mu"],"slack",r["slack"],"face-valid",r["ok"],
          "face-orbits" if r["ok"] else "failed face mask / stabilizer",
          len(r["cert"]) if r["ok"] else r["cert"])

print("discards:", dict(discards), "distinct full-dimensional hulls:",len(records))
for drop in (5,15,48):
    R = [r for r in records if r["par"][0]==drop]
    print("drop",drop,"(face-valid, x!=z, slack) histogram:",
          sorted(Counter((r["ok"],r["split"],r["slack"]) for r in R).items()))
print("least of ALL FOUR multiplicities, by face validity:",
      sorted(Counter((r["ok"],min(r["mu"])) for r in records).items()))
for title, R in [
    ("valid negative", [r for r in records if r["ok"] and min(r["mu"])<0]),
    ("invalid negative", [r for r in records if not r["ok"] and min(r["mu"])<0]),
    ("valid split", [r for r in records if r["ok"] and r["split"]]),
    ("invalid split", [r for r in records if not r["ok"] and r["split"]]),
    ("valid unsplit", [r for r in records if r["ok"] and not r["split"]])]:
    print(title,len(R))
    if R:
        best = min(R,key=lambda r:(min(r["mu"]),r["slack"],r["par"])) if "negative" in title else min(R,key=lambda r:(r["slack"],r["par"]))
        show(best)
        if title=="valid negative":
            print("input points in basis order, face masks index this list:",best["V"])
            print("face-orbit certificates (input mask, fixed point in basis):",best["cert"])
```
