```python
from pathlib import Path
from tempfile import mkdtemp
from shutil import which
import numpy as np

print("cwd entries:", sorted(p.name for p in Path.cwd().iterdir())[:80])
out = Path(mkdtemp(prefix="lookup18-", dir="."))
print("work directory:", out, "C++:", which("c++"), flush=True)

# The state is the vector of simple-coroot pairings of v^{-1}rho,
# with all four pairings of rho equal to 1. Its stabilizer is trivial.
adj = ((1, 2, 3), (0, 2, 3), (0, 1), (0, 1))
def step(A, s):
    B = A.copy()
    for j in adj[s]:
        B[:, j] += A[:, s]
    B[:, s] = -A[:, s]
    return B

def keys(A):
    assert np.abs(A).max(initial=0) < 32768
    return np.ascontiguousarray(A, dtype=np.int16).view(np.uint64).ravel()

V = [np.ones((1, 4), dtype=np.int32)]
off = [0, 1]
parent = [np.array([-1], dtype=np.int32)]
last = [np.array([4], dtype=np.uint8)]
for L in range(1, 19):
    prev = V[-1]
    chunks, ps, ss = [], [], []
    for s in range(4):
        ii = np.flatnonzero(prev[:, s] > 0)
        B = step(prev[ii], s)
        keep = (B[:, :s] > 0).all(axis=1)
        chunks.append(B[keep])
        ps.append((ii[keep] + off[-2]).astype(np.int32))
        ss.append(np.full(keep.sum(), s, dtype=np.uint8))
    V.append(np.concatenate(chunks))
    parent.append(np.concatenate(ps))
    last.append(np.concatenate(ss))
    off.append(off[-1] + len(V[-1]))

N = off[-1]
R = np.full((N, 4), -1, dtype=np.int32)
for L in range(1, 19):
    prevkeys = keys(V[L-1])
    order = np.argsort(prevkeys)
    ordered = prevkeys[order]
    for s in range(4):
        i = np.flatnonzero(V[L][:, s] < 0)
        k = keys(step(V[L][i], s))
        j = np.searchsorted(ordered, k)
        assert np.array_equal(ordered[j], k)
        lo, hi = off[L-1] + order[j], off[L] + i
        R[lo, s], R[hi, s] = hi, lo

P, S = np.concatenate(parent), np.concatenate(last)
M = np.concatenate([(A[:, 2:] < 0).all(axis=1) for A in V])
length = np.repeat(np.arange(19, dtype=np.uint8), np.diff(off))
print("group size:", N, "maxima per length:", np.bincount(length[M]).tolist())
del V, parent, last
np.savez(out/"group.npz", R=R, P=P, S=S, M=M, length=length, off=off)

# All downward reflection endpoints, not just covers. For v=P*s,
# deletion of the last letter gives P; all other deletions give u*s.
D = [np.empty((1, 0), dtype=np.int32)]
for L in range(1, 19):
    ix = slice(off[L], off[L+1])
    p, s = P[ix], S[ix]
    d = np.column_stack((p, R[D[-1][p-off[L-1]], s[:, None]]))
    assert np.all(d >= 0) and np.all(length[d] < L)
    D.append(d)
    np.save(out/f"d{L}.npy", d)

def elt(w):
    v = 0
    for ch in w:
        v = int(R[v, ord(ch)-97])
        assert v >= 0
    return v

def word(v):
    a = []
    while v:
        a.append(chr(97+S[v]))
        v = P[v]
    return "".join(a[::-1])

def ideal(w):
    a = {0}
    for ch in w:
        s = ord(ch)-97
        a.update(R[list(a), s].tolist())
    assert -1 not in a
    return a

def graph(w):
    I = ideal(w)
    deg = {v: int(length[v]) for v in I}
    for v in I:
        for u in D[length[v]][v-off[length[v]]]:
            deg[u] += 1
    return I, deg

w = "abc"*4+"d"
x, p, m, y = map(elt, ("bcacd", "bcacbd", "bcacbdc", "cacbcacd"))
I, deg = graph(w)
print("control:", len(I), deg[x], sorted((word(v), deg[v]) for v in I
      if M[v] and x in D[length[v]][v-off[length[v]]]))

# Recover all primary-seed witness-excluding tops by propagating two
# inclusive Bruhat filters. Lower covers suffice for this step.
flags = np.zeros(N, dtype=np.uint8)
flags[m], flags[y] = 1, 2
for L in range(1, 19):
    ix = slice(off[L], off[L+1])
    d = D[L]
    flags[ix] |= np.bitwise_or.reduce(np.where(length[d] == L-1, flags[d], 0), axis=1)
primary = np.flatnonzero(M & (flags == 1))
print("primary candidate tops:", len(primary), "expected 14546")
np.save(out/"primary.npy", primary)

# Test whether the four diagram images of the control top reproduce the
# radius-two neighborhood described in the log.
centers = set()
for ab in ("ab", "ba"):
    for cd in ("cd", "dc"):
        centers.add(elt(w.translate(str.maketrans("abcd", ab+cd))))
def ball(A):
    mark = np.zeros(N, dtype=bool)
    mark[list(A)] = True
    b = set(A)
    for L in range(1, 19):
        ix = slice(off[L], off[L+1])
        d = D[L]
        src = mark[ix]
        if src.any():
            u = d[src].ravel()
            b.update(u[M[u] & (length[u] == L-1)].tolist())
        if mark[off[L-1]:off[L]].any():
            hit = M[ix] & np.any(mark[d] & (length[d] == L-1), axis=1)
            b.update((off[L]+np.flatnonzero(hit)).tolist())
    return b
B = ball(ball(centers))
np.save(out/"orbitball.npy", sorted(B))
print("four-image ball:", len(centers), len(B), "logged neighborhood: 528")
```
