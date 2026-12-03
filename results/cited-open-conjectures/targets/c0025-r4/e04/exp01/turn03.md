```python
from pathlib import Path
import sys

work = Path("/tmp/tits_exact_dul51bb5")
sys.path.insert(0, str(work))
(work / "subcounts.py").write_text(r'''
import numpy as np
from fractions import Fraction
import tits as g

g.load()
with np.load(g.here / "classes.npz") as f:
    R, C = f["reps"], f["centralizers"]
sig = [g.signature(r) for r in R]
sizes = [g.N // int(c) for c in C]

def transport(x, y):
    w, h = g.conjugators(x, y)
    return g.T[w[:, None], g.P[h]]

def class_id(r):
    s = g.signature(r)
    ids = [i for i, t in enumerate(sig) if t == s]
    if len(ids) == 1:
        return ids[0]
    return next(i for i in ids if len(g.conjugators(r, R[i])[0]))

def keys(images):
    a = images.astype(np.int64)
    return (a[:, 0]*g.n + a[:, 1])*g.n + a[:, 2]

def summarize(name, H):
    # Partition H into H-classes, then identify one representative per class in G.
    m = len(H)
    rows = np.arange(m)[:, None]
    k = keys(H[:, g.base])
    ix = k.argsort()
    sk = k[ix]
    assert len(np.unique(sk)) == m
    pre = np.column_stack([np.argmax(H == b, axis=1) for b in g.base])
    assert np.all(H[rows, pre] == g.base)
    seen = np.zeros(m, dtype=bool)
    hits = [0]*len(R)
    for j in range(m):
        if seen[j]:
            continue
        r = H[j]
        ck = np.unique(keys(H[rows, r[pre]]))
        pos = np.searchsorted(sk, ck)
        assert np.all(pos < m) and np.array_equal(sk[pos], ck)
        members = ix[pos]
        assert not np.any(seen[members])
        seen[members] = True
        hits[class_id(r)] += len(members)
    assert sum(hits) == m and hits[0] == 1
    assert all(int(c)*a % m == 0 for c, a in zip(C, hits))
    marks = [int(c)*a//m for c, a in zip(C, hits)]
    assert sum(s*f for s, f in zip(sizes, marks)) == g.N
    omit = [i for i, f in enumerate(marks) if f == 0]
    D = sum(sizes[i] for i in omit)
    print(name, "|H|", m, "degree", g.N//m, "D", D,
          "delta", Fraction(D, g.N), "omitted class IDs", omit, flush=True)
    if 325*D < 89*g.N:
        print("STRICT VIOLATION; summands", [sizes[i] for i in omit], flush=True)
    return D

def line_stabilizer():
    P, T = g.P, g.T
    remaining = set(range(g.n))
    suborbits = []
    while remaining:
        o = set(map(int, P[:, min(remaining)]))
        remaining -= o
        suborbits.append(sorted(o))
    print("Point-stabilizer subdegrees:", sorted(map(len, suborbits)))
    near, = [o for o in suborbits if len(o) == 10]
    b = near[0]
    c, = set(near).intersection(map(int, T[b, near]))
    line = np.array([0, b, c])
    parts = []
    for w in line:
        mask = np.all(np.isin(T[w][P[:, line]], line), axis=1)
        parts.append(T[w][P[mask]])
    H = np.concatenate(parts)
    assert len(H) == 6144
    print("Line in the constructed point numbering:", line.tolist())
    return H

def five_normalizer():
    z = R[next(i for i,s in enumerate(sig) if s[0] == 5)]
    cent = transport(z, z)
    assert len(cent) == 50
    E = [a for a in cent if g.elemorder(a) in (1, 5)]
    zp = [g.power(z, i) for i in range(5)]
    y = next(a for a in E if not any(np.array_equal(a,b) for b in zp))
    yp = [g.power(y, i) for i in range(5)]
    assert np.array_equal(y[z], z[y])
    assert {a.tobytes() for a in E} == {a[b].tobytes() for a in zp for b in yp}
    # E is the unique Sylow 5-subgroup of C_G(u) for every nonidentity u in E.
    # Thus g normalizes E iff g z g^-1 is one of its 24 nonidentity elements.
    H = np.concatenate([transport(z, u) for u in E if not np.array_equal(u, g.I)])
    assert len(H) == 1200
    return H
''')

import subcounts as s
assert s.summarize("line parabolic", s.line_stabilizer()) == 4921344
s.summarize("N_G(5^2)", s.five_normalizer())
```
