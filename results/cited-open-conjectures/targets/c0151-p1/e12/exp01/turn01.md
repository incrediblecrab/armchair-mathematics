```python
import os
for key in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[key] = "1"

import itertools as it
import math
import random
from collections import Counter
from fractions import Fraction as F

import networkx as nx
import numpy as np
import sympy as sp

rng = random.Random(671203)
L, c = 10000, F(4, 9)
stats, unresolved, improved = Counter(), [], []

def edges(k):
    return [(i, j) for j in range(k) for i in range(j)]

def encode(A):
    return sum(int(A[i, j]) << t for t, (i, j) in enumerate(edges(len(A))))

def decode(k, code):
    A = np.zeros((k, k), dtype=np.int64)
    for t, (i, j) in enumerate(edges(k)):
        A[i, j] = A[j, i] = (code >> t) & 1
    return A

def triangles(A):
    return [(i, j, k) for i, j, k in it.combinations(range(len(A)), 3)
            if A[i,j] and A[j,k] and A[i,k]]

def legal_masks(A, tri):
    m = np.arange(1 << len(A), dtype=np.int64)
    ok = np.ones(len(m), dtype=bool)
    for I in tri:
        t = sum(1 << i for i in I)
        ok &= (m & t) != t
    return m[ok]

def gram(A, b):
    w = np.sqrt(np.array(b) / sum(b))
    d, V = np.linalg.eigh(w[:,None] * A * w)
    H = ((V * np.maximum(d, 0)) @ V.T) / (w[:,None] * w)
    cols = []
    while H.diagonal().max() > 1e-10:
        j = np.argmax(H.diagonal().round(11))
        v = H[:,j] / np.sqrt(H[j,j])
        cols.append(v)
        H = H - np.outer(v, v)
    return np.rint(L * np.array(cols).T).astype(np.int64)

def subset_quadratics(Q):
    out = [0]
    for j in range(len(Q)):
        cross = [0]
        for i in range(j):
            a = 2 * Q[j][i]
            cross += [v + a for v in cross]
        out += [q + h + Q[j][j] for q, h in zip(out, cross)]
    return out

def run(A, b):
    k, B = len(A), sum(b)
    tri = triangles(A)
    assert tri and all(not np.any(A[i] & A[j] & A[h]) for i,j,h in tri)
    masks = legal_masks(A, tri)
    R = gram(A, b)
    V = np.array(b)[:,None] * R
    K = (R @ R.T).astype(object)
    M = B * L**2
    fn = int(np.sum(np.outer(b,b).astype(object) * K * (2*L**2*A - K)))
    f = F(fn, M*M)
    if f > c:
        print("CORE CROSSING", k, encode(A), b, R.tolist(), f, flush=True)
        raise SystemExit
    E = 4*M*M - 9*fn
    T = sp.Matrix(R.T @ V)
    Vm = sp.Matrix(V)
    pending = masks.tolist()
    stats["weighted cores"] += 1
    stats["legal neighborhoods"] += len(pending)

    # For alpha=h/M, maximize Z-alpha*||y||^2 exactly by a linear solve.
    # sqrt((c-f)(||y||^4+c)) >= alpha*||y||^2 + sqrt(c*(c-f-alpha^2)).
    for num, den in [(0,1), (7,10), (2,5), (9,10), (1,5), (19,20)]:
        h = math.isqrt(E) * num // (3*den)
        inv, d = (T + h*sp.eye(T.rows)).to_DM().inv_den()
        d = int(d)
        Q = Vm * inv.to_Matrix() * Vm.T
        if d < 0:
            Q, d = -Q, -d
        q = subset_quadratics([[int(v) for v in row] for row in Q.tolist()])
        limit = 4*d*d*(E-9*h*h)
        remain = []
        for mask in pending:
            z = 9*L**2*q[mask] - 4*M*d
            if num == 0:
                stats["sup Z > c"] += int(z > 0)
                stats["positive initial derivative possible"] += int(q[mask]*f.denominator > B*d*f.numerator)
            if z > 0 and z*z > limit:
                remain.append(mask)
        stats[f"certified at {num}/{den}"] += len(pending)-len(remain)
        pending = remain
        if not pending:
            break

    if pending:
        unresolved.append((k, encode(A), b, pending))
    bits = ((masks[:,None] >> np.arange(k)) & 1)
    old = set(int(sum(int(a) << i for i,a in enumerate(row))) for row in A)
    novel = np.array([int(m) not in old and m != 0 for m in masks])
    S, U = np.linalg.eigh(np.array(T, dtype=float)/M)
    a = (bits @ V) @ U / (B*L)
    q0 = np.sum(a*a/S, axis=1)
    best = None
    for j in range(0 if pending else 1, 17):
        t = f + (c-f)/2**j
        gap, tf = float(t-f), float(t)
        keep = q0 > tf + math.sqrt(gap*tf)
        keep &= np.isin(masks, pending) if j == 0 else novel
        idx = np.flatnonzero(keep)
        if not len(idx):
            continue
        aa = a[idx]
        lo, hi = np.zeros(len(idx)), np.full(len(idx), math.sqrt(gap))
        for _ in range(36):
            h = (lo+hi)/2
            u = aa/(S+h[:,None])
            norm2 = np.sum(u*u, axis=1)
            larger = h < math.sqrt(gap)*norm2/np.sqrt(norm2**2+tf)
            lo, hi = np.where(larger,h,lo), np.where(larger,hi,h)
        u = aa/(S+((lo+hi)/2)[:,None])
        z = np.sum(2*aa*u-S*u*u, axis=1)
        score = z-tf-np.sqrt(gap*(np.sum(u*u, axis=1)**2+tf))
        good = np.flatnonzero(score > -1e-12)
        order = good[np.argsort(score[good])[::-1]]
        for s in (order if j == 0 else order[:8]):
            m = int(masks[idx[s]])
            Y = np.rint(L*(U @ u[s])).astype(np.int64)
            g = [int(v) for v in R @ Y]
            Z = F(sum(b[i]*(2*L**2*((m>>i)&1)*v-v*v) for i,v in enumerate(g)), B*L**4)
            D = F(sum(int(v)**2 for v in Y)**2, L**4)
            if not (Z > t and (Z-t)**2 > (t-f)*(D+t)):
                continue
            if j == 0:
                x = (Z-c)/(D+c)
            else:
                x = ((Z-f)/(Z+D)).limit_denominator(512)
            val = (f+2*x*Z-x*x*D)/(1+x)**2
            if x <= 0 or val <= t:
                continue
            if j == 0:
                print("CROSSING", k, encode(A), b, "R/L", R.tolist(), "mask", m,
                      "Y/L", Y.tolist(), "L", L, "f,Z,D,x,lower", f,Z,D,x,val, flush=True)
                raise SystemExit
            if best is None or val > best[0]:
                best = (val, f, k, encode(A), b, m, x)
        if best is not None:
            improved.append(best)
            break

cores = []
for k,h in [(10,3),(11,3),(13,4),(14,4),(15,4)]:
    A = np.array([[int(min(abs(i-j), k-abs(i-j)) >= h) for j in range(k)]
                  for i in range(k)], dtype=np.int64)
    cores.append(A)
for g6 in [b"I?LT]^u}W", b"I@UmfZr~_"]:
    cores.append(nx.to_numpy_array(nx.from_graph6_bytes(g6), dtype=np.int64))
for code in [6590421064352, 12608878368396]:
    cores.append(decode(10, code))

# Keep the circular 4-chromatic core on 10 cells as an induced subgraph;
# add genuinely different legal neighborhoods, not necessarily maximal ones.
for rep in range(15):
    A = cores[0].copy()
    for _ in range(1+rep%5):
        ms = legal_masks(A, triangles(A)).tolist()
        old = {sum(int(v)<<i for i,v in enumerate(row)) for row in A}
        candidates = [m for m in ms if m not in old and m.bit_count() >= 3]
        m = max(rng.sample(candidates, min(24,len(candidates))), key=int.bit_count)
        v = (m >> np.arange(len(A))) & 1
        A = np.block([[A,v[:,None]],[v[None,:],np.zeros((1,1), dtype=np.int64)]])
    cores.append(A)

for A in cores:
    k = len(A)
    for mode in range(3):
        b = [rng.randint(1,8) for _ in range(k)]
        if mode:
            I = rng.choice(triangles(A))
            for i,z in zip(I, ((14,37,59) if mode==1 else (101,107,113))):
                b[i] = z
        run(A, b)
run(cores[4], [51,10,1,1,10,50,11,1,1,10,50,10,1,1,10])

print("EXACT COUNTS", dict(stats))
print("UNRESOLVED at 4/9", sum(len(r[-1]) for r in unresolved), unresolved[:2])
print("CORES WITH EXACT NOVEL IMPROVEMENT", len(improved))
seen = set()
for label, key in [("highest lower",lambda r:r[0]), ("largest gain",lambda r:r[0]-r[1])]:
    for val,f,k,code,b,m,x in sorted(improved, key=key, reverse=True):
        if (k,code) in seen:
            continue
        seen.add((k,code))
        print(label, "cells/code/b/mask/x", k,code,b,m,str(x),
              "base lower", str(f), "extended lower", str(val))
        if len(seen) % 4 == 0:
            break
```
