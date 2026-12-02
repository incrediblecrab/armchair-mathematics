```python
import os
for key in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[key] = "1"

import numpy as np
from itertools import combinations
from fractions import Fraction

rng = np.random.default_rng(20261202)
S = 1024

def gram(K, w, sign):
    # Floating point only proposes a witness; F F^T / S^2 is exactly PSD.
    u = np.sqrt(w)
    lam, V = np.linalg.eigh(sign * K * np.outer(u, u))
    X = V * np.sqrt(np.maximum(lam, 0))
    return np.rint(S * X / u[:, None]).astype(np.int64)

def bounds(K, w, sign, lower=False):
    # Upper bound on s^+(sign * sqrt(W) K sqrt(W)) by distance to the
    # negative semidefinite cone. The dual witness gives a lower bound.
    M = sign * K * S**2
    F = gram(K, w, -sign)
    R = M + F @ F.T
    n = int(w.sum())
    def norm2(R):
        if int(np.max(np.abs(R)))**2 * n*n < 2**63:
            return int(w @ (R*R) @ w)
        return int(w.astype(object) @ (R.astype(object)**2) @ w)
    hi = Fraction(norm2(R), S**4)
    if not lower:
        return hi
    F = gram(K, w, sign)
    lo = Fraction(norm2(M) - norm2(M - F @ F.T), S**4)
    return max(0, lo), hi

for name, edges in [
    ("anti-C9", [tuple(sorted((i, (i+1) % 9))) for i in range(9)]),
    ("KG(9,2)", list(combinations(range(9), 2)))
]:
    B = np.array([[int(set(e).isdisjoint(f)) for f in edges] for e in edges],
                 dtype=np.int64)
    k = len(B)
    clique = [edges.index((i, i+1)) for i in (0, 2, 4, 6)]
    extra = [edges.index(e) for e in [(7, 8), (6, 8)] if e in edges]
    count, best, suspect = {}, {}, []
    for mode in ("interior", "clique", "split-clique"):
        eligible = certified = equality = 0
        for rep in range(1200):
            n = int(rng.choice([128, 256, 512]))
            p = rng.dirichlet(np.full(k, rng.choice([.12, .5, 1., 4., 25.])))
            if mode != "interior":
                c = np.zeros(k)
                c[clique] = .25
                if mode == "split-clique":
                    cells = [clique[-1]] + extra
                    c[cells] = .25 * rng.dirichlet(np.ones(len(cells)))
                mix = 10**rng.uniform(-2.6, -.05)
                p = (1-mix)*c + mix*p
            w0 = rng.multinomial(n, p)
            keep = w0 > 0
            w = w0[keep]
            A = B[np.ix_(keep, keep)]
            t = int(w @ A @ w)
            if 16*t <= 9*n*n:
                continue
            eligible += 1
            D = Fraction(3*n*n, 4) - t
            H = 1-A
            if D == 0:
                # A symmetric 0/1 reflexive relation is PSD if it is a
                # disjoint union of all-ones blocks (transitivity suffices).
                assert not np.any((H @ H > 0) & (H == 0))
                equality += 1
                certified += 1
                continue
            hi = bounds(H, w, -1)
            if 4*hi <= 3*D:
                certified += 1
            else:
                suspect.append((str(mode), w0.tolist(), str(hi/D)))
            u = np.sqrt(w)
            l = np.minimum(np.linalg.eigvalsh(H * np.outer(u,u)), 0)
            r = float(l @ l)/float(D)
            if mode not in best or r > best[mode][0]:
                best[mode] = (r, w0.copy())
        count[mode] = (eligible, certified, equality)
    print(name, "counts (eligible, exactly certified, zero deficit):", count)
    for mode, (_, w0) in best.items():
        keep = w0 > 0
        w, A = w0[keep], B[np.ix_(keep,keep)]
        n, t = int(w.sum()), int(w @ A @ w)
        D = Fraction(3*n*n, 4) - t
        lo, hi = bounds(1-A, w, -1, True)
        pl, ph = bounds(A, w, 1, True)
        print(mode, "weights", w0.tolist(), "2m", t,
              "s-(H)/D interval", str(lo/D), str(hi/D),
              "s+(A)/n^2 interval", str(pl/n**2), str(ph/n**2))
    print("uncertified:", len(suspect), suspect[:3], flush=True)
```
