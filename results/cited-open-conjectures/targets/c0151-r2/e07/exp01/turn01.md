```python
from pathlib import Path
from itertools import combinations, permutations, product
from math import gcd
from fractions import Fraction
import base64, binascii, hashlib, re, tempfile, zlib
import numpy as np
from scipy.optimize import linprog

wanted = "100b952e4e29f97633c8433e6f905572880e450425234fcd07b81f7a34687180"
matches = []
checked = 0
for f in Path.cwd().iterdir():
    if not re.search(r"turn[-_ ]?0?9|certific|^cert[._-]|100b952e", f.name, re.I):
        continue
    if f.is_symlink() or not f.is_file() or f.stat().st_size > 4_000_000:
        continue
    checked += 1
    raw = f.read_bytes()
    candidates = [raw]
    try:
        candidates.append(base64.b64decode(b"".join(raw.split()), validate=True))
    except (ValueError, binascii.Error):
        pass
    for b in candidates[:]:
        for w in (15, 31):
            try:
                dec = zlib.decompressobj(w)
                out = dec.decompress(b, 4_000_001)
                if dec.eof and len(out) <= 4_000_000:
                    candidates.append(out)
            except zlib.error:
                pass
    for b in candidates:
        if hashlib.sha256(b).hexdigest() == wanted:
            matches.append((f.name, len(b), b[:100]))
            break
print("Original certificate: candidate files checked =", checked, "digest matches =", matches)

pairs = list(combinations(range(6), 2))
perms = np.array(list(permutations(range(6))))
weights = 1 << np.arange(15)
I, J = np.array(pairs).T
def edgesum(a, r):
    return sum((a[..., i, j].astype(np.int64) << k)
               for k, (i, j) in enumerate(combinations(range(r), 2))) if r >= 2 else np.zeros(a.shape[:-2], dtype=np.int64)

allm = np.arange(1 << 15)
allowed = np.ones(1 << 15, dtype=bool)
for q in combinations(range(6), 4):
    km = sum(1 << pairs.index(e) for e in combinations(q, 2))
    allowed &= (allm & km) != km
owner = np.full(1 << 15, -1, dtype=int)
reps, arrays = [], []
for h in allm[allowed]:
    if owner[h] >= 0:
        continue
    a = np.zeros((6, 6), dtype=np.int64)
    a[I, J] = a[J, I] = (h & weights) != 0
    rel = a[perms[:, :, None], perms[:, None, :]]
    orbit = rel[:, I, J] @ weights
    assert np.all(allowed[orbit]) and np.all(owner[orbit] == -1)
    owner[orbit] = len(reps)
    reps.append(int(h))
    arrays.append(rel.astype(np.int8))
A = np.stack(arrays)
N = len(reps)
assert N == 120 and (owner >= 0).sum() == allowed.sum() == 27626

u = np.array([0, 1, -1, 0], dtype=np.int64)
z = np.array([5, 4, 4, -8], dtype=np.int64)
M = 48*np.outer(u, u) + np.outer(z, z)
def kernel_num(a, b):
    px = 2*A[:, :, a, 0] + A[:, :, b, 0]
    py = 2*A[:, :, a, 1] + A[:, :, b, 1]
    return M[px, py]
# Slots 0,1 are x,y; slots 2,3 and 4,5 are independent ordered edge roots.
xy = 96*A[:, :, 0, 1].astype(np.int64)
raw = A[:, :, 2, 3]*A[:, :, 4, 5]*(4096-(xy+kernel_num(2, 3))*(xy+kernel_num(4, 5)))
bad = np.zeros(N, dtype=bool)
for i, j, k in combinations(range(6), 3):
    bad |= (A[:, 0, i, j]+A[:, 0, i, k]+A[:, 0, j, k] == 1)
den = 5898240
target = 640*raw.sum(axis=1)-720*17*bad.astype(np.int64)
print("Masks, classes, classes with a one-edge triple:", allowed.sum(), N, bad.sum())
print("Bare symmetrized target: negative / zero / positive classes:",
      (target < 0).sum(), (target == 0).sum(), (target > 0).sum(),
      "; minimum =", Fraction(int(target.min()), 720*den))

def check_collisions(a):
    n = len(a)
    draws = np.array(list(product(range(n), repeat=6)))
    masks = a[draws[:, I], draws[:, J]] @ weights
    assert np.all(owner[masks] >= 0)
    e = int(a.sum())
    total = np.zeros_like(a, dtype=np.int64)
    for i, j in zip(*a.nonzero()):
        p = 2*a[i]+a[j]
        total += M[p[:, None], p[None, :]]
    direct = 640*(4096*e**2*n**2-int(((96*e*a+total)**2).sum())) - 17*int(bad[owner[masks]].sum())
    assert int(target[owner[masks]].sum()) == 720*direct
    return Fraction(direct, den*n**6)
tri = np.ones((3, 3), dtype=np.int64)-np.eye(3, dtype=np.int64)
paw = np.zeros((4, 4), dtype=np.int64)
paw[:3, :3] = tri
paw[0, 3] = paw[3, 0] = 1
print("Direct with-replacement target, K3 and triangle with pendant edge:",
      check_collisions(tri), check_collisions(paw))

# Construct exact integer coefficient tables for a replacement certificate.
# A root type is a fixed labeled graph. Its two flag extensions are
# conditionally independent uniform draws, without any distinctness constraint.
def flag(a, r, slots):
    if r == 0:
        i, j, k = slots
        return a[..., i, j]+a[..., i, k]+a[..., j, k]
    pat = [sum((1 << h)*a[..., h, i].astype(np.int64) for h in range(r)) for i in slots]
    if r == 4:
        return pat[0]
    i, j = slots
    return 2*(4*np.minimum(*pat)+np.maximum(*pat))+a[..., i, j]

def roottypes(r):
    if not r:
        return [0]
    out = []
    for h in sorted(set(edgesum(A, r).ravel())):
        a = np.zeros((r, r), dtype=np.int64)
        for k, (i, j) in enumerate(combinations(range(r), 2)):
            a[i, j] = a[j, i] = (int(h) >> k) & 1
        if all(int(edgesum(a[np.ix_(p, p)], r)) >= h for p in permutations(range(r))):
            out.append(int(h))
    return out

features, Ds, dnames, meta = [], [], [], []
rows = np.broadcast_to(np.arange(N)[:, None], (N, 720))
for r in (0, 2, 4):
    s = (6-r)//2
    roots = edgesum(A, r)
    f = flag(A, r, range(r, r+s))
    g = flag(A, r, range(r+s, 6))
    for h in roottypes(r):
        take = roots == h
        ids = np.unique(f[take])
        L = len(ids)
        fi, gi = np.searchsorted(ids, f[take]), np.searchsorted(ids, g[take])
        C = np.bincount((rows[take]*L+fi)*L+gi, minlength=N*L*L).reshape(N, L, L)
        assert np.array_equal(C, C.transpose(0, 2, 1))
        p = np.zeros(L, dtype=np.int64)
        for colors in product(range(3), repeat=r):
            v = np.array(colors, dtype=int)
            if int(edgesum(v[:, None] != v[None, :], r)) != h:
                continue
            for ext in product(range(3), repeat=s):
                v = np.array(colors+ext)
                idx = flag((v[:, None] != v[None, :]).astype(np.int64), r, range(r, r+s))
                p[np.searchsorted(ids, idx)] += 1
            break
        # Every retained direction vanishes in expectation at balanced T3.
        eye = np.eye(L, dtype=np.int64)
        if p.any():
            k = int(p.argmax())
            Q = np.stack([(p[k]*eye[j]-p[j]*eye[k])//gcd(int(p[k]), int(p[j]))
                          for j in range(L) if j != k]) if L > 1 else eye[:0]
        else:
            Q = eye
        assert np.all(Q @ p == 0)
        if len(Q):
            features.append(Q @ C @ Q.T)
            meta.append((r, h, ids.tolist(), Q.tolist()))
        if r == 4:
            edge = A[:, :, 4, 5].astype(np.int64)
            if not p.any():
                Ds.append(((9*edge-4)*take).sum(axis=1))
                dnames.append(("9delta-4", h))
            Ds.append(((2-3*edge)*take).sum(axis=1))
            dnames.append(("2-3delta", h))
D = np.column_stack(Ds)
with tempfile.NamedTemporaryFile(prefix="k4_edge_root_", suffix=".npz", dir=".", delete=False) as t:
    import json
    np.savez_compressed(t, reps=reps, owner=owner, target=target, bad=bad, D=D,
                        meta=json.dumps(meta), dnames=json.dumps(dnames),
                        **{f"F{i}": v for i, v in enumerate(features)})
    fname = Path(t.name).name
print("Reconstruction tables:", fname, "flag dimensions =", [v.shape[1] for v in features],
      "density columns =", len(Ds))

# First try rational rank-one directions with at most two nonzero coordinates.
cols = list(D.T)
for F in features:
    d = F.shape[1]
    for i in range(d):
        cols.append(F[:, i, i])
        for j in range(i):
            base = F[:, i, i]+F[:, j, j]
            cols.extend((base+2*F[:, i, j], base-2*F[:, i, j]))
X = np.column_stack(cols)/720
res = linprog(np.r_[np.zeros(X.shape[1]), -1.],
              A_ub=np.column_stack((X, bad)), b_ub=target/(720*den),
              bounds=[(0, None)]*X.shape[1]+[(None, None)], method="highs")
print("Initial rank-one LP (discovery only):", res.message,
      "; bad-class margin =", res.x[-1] if res.success else None)
```
