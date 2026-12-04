```python
from itertools import combinations
from collections import Counter
import numpy as np
from sympy import Matrix

I = np.int64
def v(n):
    return np.array([(n >> k) & 1 for k in range(6)], dtype=I)

a, b, c = v(3), v(22), v(25)
B = np.stack([v(k) for k in (5, 10, 48, 3, 22, 25)], axis=1)
det = abs(int(Matrix(B).det()))
adj = np.array(Matrix(B).adjugate(), dtype=I)
perm = [np.array([j ^ k for j in range(4)] +
                 ([5, 4] if k & 2 else [4, 5])) for k in range(4)]
assert det == 4 and all(not np.any(adj @ B[p] % det) for p in perm)

def orbit(x):
    return sorted({tuple(map(int, x[p])) for p in perm})

def cap(i, j):
    return np.array([i, i, j, j, 2, 0], dtype=I)

# The h-fixed bottom slice is (x,x,z,z,0,0), 0<=x,z<=1:
# the four corners are 0, a, ga, v15, and the layer lies in the unit box.
# The doubled h-fixed open midline of the rectangle is b+c+t*a,
# min(0,2e)<t<max(0,2e). Thus j+z=1 and i+x is in (lo,hi).
def caps(e):
    lo, hi = sorted((1, 1 + 2*e))
    out = []
    for i in range(lo-1, hi+1):
        for j in (0, 1):
            if max(i, lo) >= min(i+1, hi):
                continue
            y = cap(i, j)
            if np.any(adj @ y % det):
                continue
            qs = [q for q in (v(0), a, a[perm[2]], v(15))
                  if q[2]+j == 1 and lo < q[0]+i < hi]
            assert qs
            out.append((i, j))
    assert np.array_equal(cap(e, 1), b+c+(e-1)*a)
    return out

# All facet candidates are computed by integer maximal minors. A facet
# contains six affinely independent generators; the seventh-coordinate
# homogenization lets one also certify dimension after each deletion.
labels = ("0", "3", "5", "15", "22", "shift", "cap")
def prepare(e, i, j):
    seeds = [v(0), a, v(5), v(15), b, b+e*a, cap(i,j)]
    vs, lab = [], []
    for name, seed in zip(labels, seeds):
        o = orbit(seed)
        vs.extend(o)
        lab.extend([name]*len(o))
    assert len(set(vs)) == len(vs)
    V = np.array(vs, dtype=I)
    X = np.column_stack((V, np.ones(len(V), dtype=I)))
    J = np.array(list(combinations(range(len(V)), 6)))
    A = X[J]
    minors = {(): np.ones(len(J), dtype=I)}
    for k in range(1, 7):
        nxt = {}
        for C in combinations(range(7), k):
            z = np.zeros(len(J), dtype=I)
            for s, col in enumerate(C):
                term = A[:, k-1, col] * minors[C[:s]+C[s+1:]]
                if (s+k-1) % 2:
                    z -= term
                else:
                    z += term
            nxt[C] = z
        minors = nxt
    N = np.stack([(-1)**k * minors[tuple(z for z in range(7) if z != k)]
                  for k in range(7)], axis=1)
    N //= np.maximum(1, np.gcd.reduce(abs(N), axis=1))[:, None]
    D = N @ X.T
    assert not np.any(np.take_along_axis(D, J, axis=1))
    return V, np.array(lab), J, N, D

def hull(data, deletion):
    V, lab, J, N, D = data
    keep = lab != deletion
    rows = keep[J].all(axis=1)
    d, n = D[rows][:, keep], N[rows]
    hi, lo = d.max(axis=1), d.min(axis=1)
    if not np.any(hi > lo):
        return None
    H = np.unique(np.vstack((n[(hi == 0) & (lo < 0)],
                             -n[(lo == 0) & (hi > 0)])), axis=0)
    V = V[keep]
    slack = V @ H[:, :6].T + H[:, 6]
    assert slack.max() == 0 and np.all((slack == 0).sum(axis=0) >= 6)
    return V, H

def grid(V, m, k):
    p = perm[k]
    groups = [sorted({z, int(p[z])}) for z in range(6) if z <= p[z]]
    lo, hi = m*V.min(axis=0), m*V.max(axis=0)
    ranges = [np.arange(max(lo[G]), min(hi[G])+1, dtype=I) for G in groups]
    cols = np.meshgrid(*ranges, indexing="ij")
    U = np.empty((cols[0].size, 6), dtype=I)
    for G, col in zip(groups, cols):
        U[:, G] = col.reshape(-1, 1)
    return U[(U @ adj.T % det == 0).all(axis=1)]

def small_counts(V, H, m, facet_masks=()):
    C, T = np.zeros(4, dtype=I), np.zeros(4, dtype=I)
    witnesses = []
    U = grid(V, m, 0)
    for start in range(0, len(U), 4096):
        Z = U[start:start+4096]
        S = Z @ H[:, :6].T + m*H[:, 6]
        ok = (S <= 0).all(axis=1)
        S, Z = S[ok], Z[ok]
        interior = (S < 0).all(axis=1)
        fixed = np.stack([(Z == Z[:, p]).all(axis=1) for p in perm], axis=1)
        C += fixed.sum(axis=0)
        T += fixed[interior].sum(axis=0)
        if facet_masks:
            for row, f in zip(S, fixed):
                mf = (1 << len(V))-1
                for z in np.flatnonzero(row == 0):
                    mf &= facet_masks[z]
                witnesses.append((mf, sum(1 << k for k in range(4) if f[k])))
    return C, T, witnesses

def fixed_count(V, H, m, k):
    U = grid(V, m, k)
    return sum(int((Z @ H[:, :6].T + m*H[:, 6] <= 0).all(axis=1).sum())
               for z in range(0, len(U), 4096) for Z in [U[z:z+4096]])

def mask(bools):
    return sum(1 << int(z) for z in np.flatnonzero(bools))

def face_test(V, H, facets, witnesses):
    n = len(V)
    root = (1 << n)-1
    levels = [set() for _ in range(n+1)]
    levels[n].add(root)
    dim = {root: 6}
    # Longest chains of facet intersections give exact codimensions.
    for sz in range(n, 0, -1):
        for F in levels[sz]:
            for A in facets:
                E = F & A
                if E != F:
                    levels[E.bit_count()].add(E)
                    dim[E] = min(dim.get(E, 7), dim[F]-1)
    assert dim[0] == -1 and all(dim.get(1 << z) == 0 for z in range(n))
    ix = {tuple(x): z for z, x in enumerate(V)}
    maps = [[1 << ix[tuple(x[p])] for x in V] for p in perm]
    seen, bad = set(), []
    prof = Counter()
    for F in sorted(dim, key=lambda x: (dim[x], x.bit_count(), x)):
        if dim[F] < 2 or F in seen:
            continue
        inds = [z for z in range(n) if F & (1 << z)]
        imgs = [sum(mp[z] for z in inds) for mp in maps]
        seen.update(imgs)
        stab = sum(1 << k for k in range(4) if imgs[k] == F)
        prof[dim[F]] += 1
        if not any((stab & w) == stab and (mf & F) == mf for mf, w in witnesses):
            bad.append((dim[F], F, stab))
    assert prof[6] == 1
    cert = None
    if bad:
        d, F, stab = bad[0]
        ids = [z for z, A in enumerate(facets) if (A & F) == F]
        eq = H[ids].sum(axis=0)
        eq //= max(1, int(np.gcd.reduce(abs(eq))))
        assert mask(V @ eq[:6] + eq[6] == 0) == F
        cert = (d, [k for k in range(4) if stab & (1 << k)],
                eq.tolist(), [tuple(map(int, x)) for z, x in enumerate(V) if F & (1 << z)])
    return tuple(prof[k] for k in range(2, 7)), len(bad), cert

den = []
for k in range(4):
    flips = sum(perm[k][z] > z for z in range(6))
    poly = np.array([1], dtype=I)
    for f in [[1,-1]]*(7-flips) + [[1,1]]*flips:
        poly = np.convolve(poly, f)
    den.append(poly)
den = np.array(den)
chars = np.array([[1,1,1,1], [1,1,-1,-1], [1,-1,1,-1], [1,-1,-1,1]], dtype=I)

def examine(data, deletion, key):
    obj = hull(data, deletion)
    if obj is None:
        return None
    V, H = obj
    facets = [mask(row) for row in (V @ H[:, :6].T + H[:, 6] == 0).T]
    C, T = [np.ones(4, dtype=I)], [np.zeros(4, dtype=I)]
    for m in (1, 2, 3):
        cm, tm, ws = small_counts(V, H, m, facets if m == 1 else ())
        C.append(cm)
        T.append(tm)
        if m == 1:
            profile, bad, cert = face_test(V, H, facets, ws)
    phi = np.zeros((7, 4), dtype=I)
    for m in range(4):
        phi[m] = sum(den[:,z]*C[m-z] for z in range(m+1))
    assert not np.any(phi[:4] @ chars.T % 4)
    if not bad:
        # At identity polynomiality is ordinary Ehrhart theory. Reciprocity
        # gives the upper three coefficients from interior counts at 1,2,3.
        # For involutions, VERIFY the resulting polynomial, not just its prefix.
        for m in (1, 2, 3):
            phi[7-m] = sum(den[:,z]*T[m-z] for z in range(m))
        for k in (1, 2, 3):
            f = 6 - sum(perm[k][z] > z for z in range(6))
            pred = []
            for m in range(2*f+2):
                pred.append((int(phi[m,k]) if m <= 6 else 0) -
                            sum(int(den[k,z])*pred[m-z] for z in range(1,min(7,m)+1)))
                actual = int(C[m][k]) if m <= 3 else fixed_count(V, H, m, k)
                assert pred[m] == actual, ("polynomial mismatch", key, k, m, pred[m], actual)
            # Each parity constituent has degree <= f on both sides:
            # denominator of P_k divides 2, and D_k=(1-t)^(f+1)(1+t)^(6-f).
        assert not np.any(phi @ chars.T % 4)
    mult = phi @ chars.T // 4
    return dict(profile=profile, bad=bad, cert=cert, C=np.array(C[1:]).tolist(),
                phi3=phi[3].tolist(), mult3=mult[3].tolist(),
                mult=mult.tolist() if not bad else None)

print("caps (+,-):", caps(1), caps(-1), "det(L):", det, flush=True)
data, results = {}, {}
primary = [(e, e, 1, "-") for e in (1, -1)]
jobs = primary + [(e,i,j,z) for e in (1,-1) for i,j in caps(e)
                  for z in ("-",)+labels[:-1] if (e,i,j,z) not in primary]
for key in jobs:
    e, i, j, z = key
    if key[:3] not in data:
        data[key[:3]] = prepare(e,i,j)
    R = examine(data[key[:3]], z, key)
    results[key] = R
    if key in primary:
        print("PRIMARY", key, R, flush=True)
    elif R is not None and R["bad"] == 0:
        print("PASS", key, R, flush=True)

for e in (1,-1):
    V, H = hull(data[e,e,1], "cap")
    C = [small_counts(V,H,m)[0].tolist() for m in (1,2,3)]
    assert C == [[14,4,4,2],[89,19,11,9],[371,41,23,13]], C
print("control counts reproduced for both signs")
print("rows: sign,i,j; columns no deletion,0,3,5,15,22,shift; entries bad-face-orbits:lambda3")
for e in (1,-1):
    for i,j in caps(e):
        row = [results[e,i,j,z] for z in ("-",)+labels[:-1]]
        print((e,i,j), " ".join("lowdim" if R is None else
               f"{R['bad']}:{R['mult3'][1]}" for R in row))
live = [R for R in results.values() if R is not None]
print("full-dimensional / passing / negative lambda3 / other negative degree-3 entries:",
      len(live), sum(not R["bad"] for R in live),
      sum(R["mult3"][1] < 0 for R in live),
      sum(any(R["mult3"][k] < 0 for k in (0,2,3)) for R in live))
print("face-valid negatives, by (sign,i,j,deletion),degree,irrep,multiplicity:",
      [(key,d,k,x) for key,R in results.items() if R and not R["bad"]
       for d,row in enumerate(R["mult"]) for k,x in enumerate(row) if x < 0])
```
