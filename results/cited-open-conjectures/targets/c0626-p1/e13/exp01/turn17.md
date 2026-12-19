```python
from itertools import combinations
from collections import Counter
import numpy as np

# End-to-end audit on explicit cap families for the independent core and
# both exceptional dependent cores. Compare the pair-removal test, the
# matching lift, and the full indexed coefficient after deletion.
def space(r):
    p = 3**np.arange(r, dtype=np.int32)
    return p, np.arange(3**r, dtype=np.int32)[:, None] // p % 3

def quotient(x, rows):
    a = np.asarray(rows, dtype=np.int32).reshape(-1, x.shape[1]).copy() % 3
    x = x.copy() % 3
    piv = []
    for j in range(a.shape[1]):
        k = len(piv)
        nz = np.flatnonzero(a[k:, j])
        if not len(nz):
            continue
        i = k + int(nz[0])
        a[[k, i]] = a[[i, k]]
        u = a[k] * a[k, j] % 3
        a = (a - a[:, j, None]*u) % 3
        a[k] = u
        x = (x - x[:, j, None]*u) % 3
        piv.append(j)
    return np.delete(x, piv, axis=1)

def dp(seq, r, h):
    p, v = space(r)
    z = np.zeros((h+1, len(v)), dtype=np.int64)
    z[0, 0] = 1
    for a in seq:
        z[1:] += z[:-1][:, ((v-a) % 3) @ p]
    return z

def match(s):
    if not s:
        yield ()
    for i in range(1, len(s)):
        for t in match(s[1:i] + s[i+1:]):
            yield ((s[0], s[i]),) + t

p7, G = space(7)
p5, B5 = space(5)
simplex = np.vstack((np.eye(5, dtype=int), np.zeros(5, dtype=int)))
for rel in (0, 1, 134):
    D = quotient(simplex, [] if not rel else [B5[rel]])
    b = D.shape[1]
    sig = D.sum(axis=0) % 3
    pb, B = space(b)
    D = np.pad(D, ((0,0),(0,7-b)))
    core = np.repeat(D, 2, axis=0)

    # In rank five every transverse cell has two points with common
    # actual difference direction e1. In rank four use the 18 distinct
    # transverse points on the two parallel planes z=0,1.
    W = []
    for j in range(9 if b == 5 else 18):
        y = [(j // 3**i) % 3 for i in range(7-b)]
        x = np.zeros(b, dtype=int)
        x[int(b == 5)] = y[0]**2 + y[1]**2
        if j == 0:
            x += -sig if b == 5 else sig
        for sign in ((1, -1) if b == 5 else (0,)):
            xx = x.copy()
            xx[0] += sign
            W.append(list(xx % 3) + y)
    W = np.array(W)
    assert len(set(W @ p7)) == 18 and not np.any((W.sum(0)+core.sum(0)) % 3)

    wd = dp(W, 7, 15)
    cd = dp(core, 7, 12)
    ci = [np.flatnonzero(row) for row in cd]
    shifts = np.pad(B, ((0,0),(0,7-b)))
    counts = []
    for si, shift in enumerate(shifts):
        pts = np.unique(np.vstack((D, (W+shift) % 3)) @ p7)
        a, c = np.triu_indices(len(pts), 1)
        if np.isin(((-G[pts[a]]-G[pts[c]]) % 3) @ p7, pts).any():
            continue
        by_k = [int(cd[k, ix] @ wd[15-k, ((-G[ix]-(15-k)*shift) % 3) @ p7])
                for k, ix in enumerate(ci)]
        counts.append((sum(by_k), si, by_k[6]))
    assert counts and all(n > 0 and n % 2 == 0 for n, _, _ in counts)
    n, si, sixnine = min(counts)
    ws = (W + shifts[si]) % 3
    T = np.vstack((core, ws))
    assert dp(T, 7, 15)[15, 0] == n
    assert 2*dp(T[:-1], 7, 15)[15, 0] == n
    print("relation, cap shifts, minimum and maximum indexed N15 after deletion, "
          "minimizing shift code, six-core/nine-singleton indexed count at minimum:",
          rel, len(counts), n//2, max(t[0] for t in counts)//2, si, sixnine, flush=True)

    audit = Counter()
    for m in match(tuple(range(6))):
        q = quotient(ws, [D[i]-D[j] for i,j in m])
        r = q.shape[1]
        pr, Q = space(r)
        target = int(((2*q.sum(0)) % 3) @ pr)
        matched = int(dp(q, r, 9)[9, target])
        feasible = passed = 0
        for dc in np.flatnonzero(np.arange(len(Q)) < ((-Q) % 3) @ pr):
            line = quotient(q, [Q[dc]])
            pl, Z = space(r-1)
            lc = line @ pl
            cap = {}
            totals = np.bincount(lc, minlength=len(Z))
            for u in np.flatnonzero(totals >= 2):
                occ = np.unique(q[lc == u] @ pr, return_counts=True)[1]
                cap[u] = min(int(totals[u])//2, int(totals[u]-occ.max()))
            use = [u for u in cap if cap[u]]
            for i, u in enumerate(use):
                for w in use[i:]:
                    if w == u and cap[u] < 2:
                        continue
                    rem = totals.copy()
                    rem[u] -= 2
                    rem[w] -= 2
                    assert rem.sum() == 14 and rem.min() >= 0
                    s = np.repeat(Z, rem, axis=0)
                    t = int(((2*s.sum(0)) % 3) @ pl)
                    feasible += 1
                    passed += int(dp(s, r-1, 7)[7, t] > 0)
        assert not passed or matched
        audit[r, "matchings"] += 1
        audit[r, "matching hits"] += int(matched > 0)
        audit[r, "feasible line removals"] += feasible
        audit[r, "removals with a seven-split"] += passed
    print("all line-removal choices at minimizing shift, by actual quotient rank:",
          sorted(audit.items()), flush=True)
```
