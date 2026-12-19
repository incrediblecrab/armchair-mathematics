```python
from itertools import product
from time import monotonic
from collections import Counter
import numpy as np

# Unrestricted rank-five bases at larger exponents. A partial set of
# F-columns is discarded only if dependent mod p or if it gives a witness.
def scan(q, p, budget):
    r, H = 5, 5*(q-1)
    targets = (H, H-3, H+2, 5*q)
    deadline = monotonic() + budget
    powers = q**np.arange(4, -1, -1)
    pp = p**np.arange(4, -1, -1)
    V = np.arange(q**5)[:, None] // powers % q
    vmod = (V % p) @ pp
    a0 = ((-V) % q).sum(axis=1)
    a1 = 1 + ((-1-V) % q).sum(axis=1)
    good = np.array([np.isin(a0+s, targets) | np.isin(a1+s, targets)
                     for s in range(H+1)])
    G = np.flatnonzero(vmod)
    for m in range(1, q):
        G = G[~good[m, ((m*V[G]) % q) @ powers]]
    # Order first by the row-permutation orbit of a column, then lexically.
    order = np.argsort((np.sort(V[G],axis=1) @ powers)*np.int64(q**5) + G)
    G = G[order]

    # Pack five coordinates with enough room to add two residues without
    # inter-coordinate carries. Two short LUTs unpack and reduce modulo q.
    bits = (2*q-2).bit_length()
    bp = 1 << (bits*np.arange(4,-1,-1))
    pack = np.array([((m*V) % q) @ bp for m in range(q)])
    def lut(n):
        pos = np.arange(n-1,-1,-1)
        return (((np.arange(1 << (bits*n))[:,None] >> (bits*pos)) %
                 (1 << bits)) % q) @ (q**pos)
    lo, hi = lut(2), lut(3)*q**2
    mask = (1 << (2*bits))-1

    trials = {}
    for d in range(1,5):
        # Earlier prefix already checked. Only combinations using BOTH the
        # last prefix column and the new column can supply new witnesses.
        t = [u for u in product(range(q), repeat=d+1) if u[-1] and u[-2]]
        t.sort(key=lambda u: (sum(a != 0 for a in u), sum(u)))
        t = np.array(t)
        trials[d] = (t[:,:-1], t[:,-1], t.sum(axis=1))

    visited = Counter()
    survivor = []
    def walk(P, cand, span):
        if monotonic() > deadline:
            raise TimeoutError
        d = len(P)
        if d:
            cand = cand[~np.isin(vmod[cand], span @ pp)]
            if not len(cand):
                return
            t, mult, sums = trials[d]
            A = V[list(P)]
            step = max(4, min(256, 20000//len(cand)))
            for i in range(0,len(t),step):
                s = slice(i,i+step)
                off = ((t[s] @ A) % q) @ bp
                packed = off[:,None] + pack[mult[s,None],cand[None,:]]
                ids = hi[packed >> (2*bits)] + lo[packed & mask]
                cand = cand[~np.any(good[sums[s,None],ids],axis=0)]
                if not len(cand):
                    return

        # The pointwise stabilizer of the ordered prefix permutes identical
        # coordinate rows. Try the lexicographically least next column in
        # each such orbit. Pass ALL surviving later columns to its child.
        canonical = np.ones(len(cand), dtype=bool)
        for i in range(5):
            for j in range(i+1,5):
                if all(V[g,i] == V[g,j] for g in P):
                    canonical &= V[cand,i] <= V[cand,j]
        for k in np.flatnonzero(canonical):
            g = int(cand[k])
            visited[d+1] += 1
            if d+1 == 5:
                survivor.append(V[list(P+(g,))].tolist())
                return
            if k+1 < len(cand):
                bigger = ((span[None,:,:] + np.arange(p)[:,None,None]*V[g]) % p
                          ).reshape(-1,5)
                walk(P+(g,), cand[k+1:], bigger)
                if survivor:
                    return

    status = "complete"
    try:
        walk((), G, np.zeros((1,5), dtype=np.int64))
    except TimeoutError:
        status = "time limit; not exhaustive"
    print("q =",q, status,"labeled surviving singles =",len(G),
          "visited witness-free ordered-prefix representatives =",dict(visited),
          "first full basis needing h =",survivor,flush=True)

for q,p,budget in ((7,7,90),(8,2,100),(9,3,85)):
    scan(q,p,budget)
```
