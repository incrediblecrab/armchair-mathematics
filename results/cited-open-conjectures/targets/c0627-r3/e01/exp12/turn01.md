```python
from itertools import product
from collections import Counter
from math import comb, prod
import random
import numpy as np
import networkx as nx

# Five e-rows, six f-columns; e_1 is the first row basis vector.
AP = np.array(list(product(range(7), repeat=5)), dtype=np.int64)
BP = np.array(list(product(range(5), repeat=6)), dtype=np.int64)
rng = random.Random(110016)

def tables(q):
    top = [q-1]*11 + [q//2-1]*30
    deficit = sum(top) - (22*q-11)
    b, rem = divmod(11*q, 30)
    yield "balanced", top[:11] + [b + (i < rem) for i in range(30)]
    for mode in ("edge-packed", "column-star", "basis-packed", "mixed-packed", "grid-loss"):
        for _ in range(8):
            c, left = top.copy(), deficit
            order = list(range(41))
            rng.shuffle(order)
            if mode == "edge-packed":
                order = [i for i in order if i >= 11]
            elif mode == "basis-packed":
                order = [i for i in order if i < 11]
            elif mode == "column-star":
                cols = list(range(6))
                rng.shuffle(cols)
                order = [i for j in cols for i in order
                         if i == 5+j or (i >= 11 and (i-11)%6 == j)]
            if mode == "grid-loss":
                while left:
                    i = rng.choice([i for i in order if c[i]])
                    z = min(left, c[i], q//8)
                    c[i] -= z
                    left -= z
            else:
                for i in order:
                    z = min(left, c[i])
                    c[i] -= z
                    left -= z
                    if not left:
                        break
            assert left == 0 and sum(c) == 22*q-11
            yield mode, c

def flow(M, T, rl, ru, cl, cu):
    g = nx.DiGraph()
    demands = [-T] + [0]*11 + [T]
    def arc(a, b, lo, hi):
        lo, hi = int(lo), int(hi)
        demands[a] += lo
        demands[b] -= lo
        g.add_edge(a, b, capacity=hi-lo)
    for i in range(5):
        arc(0, 1+i, rl[i], ru[i])
        for j in range(6):
            arc(1+i, 6+j, 0, M[i,j])
    for j in range(6):
        arc(6+j, 12, cl[j], cu[j])
    nx.set_node_attributes(g, dict(enumerate(demands)), "demand")
    try:
        _, f = nx.network_simplex(g)
    except nx.NetworkXUnfeasible:
        return None
    return np.array([[f[1+i][6+j] for j in range(6)] for i in range(5)])

def find(q, caps, h):
    # Search on the q/h grid. Any witness lifts exactly to exponent q.
    d = q//h
    c = np.array(caps)//d
    u, v, M = c[:5], c[5:11], c[11:].reshape(5,6)
    R, C, m, H = M.sum(1), M.sum(0), int(M.sum()), h//2
    al, au = np.maximum(0, H*AP-u//2), np.minimum(R, H*AP)
    bl, bu = H*BP, np.minimum(C, H*BP+v//2)
    def prepare(P, lo, hi):
        ok = np.all(lo <= hi, axis=1)
        p, l, r = P[ok], lo[ok], hi[ok]
        return p, l, r, p.sum(1), l.sum(1), r.sum(1)
    a, b = prepare(AP, al, au), prepare(BP, bl, bu)
    def shortlist(data, T, margins):
        p, l, r, s, ls, rs = data
        ix = np.flatnonzero((ls <= T) & (T <= rs))
        score = np.abs(m*(l[ix]+r[ix])-2*T*margins).sum(1)
        out = {}
        for k in np.unique(s[ix]):
            ids = np.flatnonzero(s[ix] == k)
            best = ids[np.argsort(score[ids], kind="stable")[:4]]
            out[int(k)] = [(int(score[j]), int(ix[j])) for j in best]
        return out
    effective = m + 2*int((u//2).sum()+(v//2).sum())
    for ell in sorted(range(min(11, m//h)+1), key=lambda x: abs(x*effective-11*m)):
        T = ell*h
        aa, bb = shortlist(a,T,R), shortlist(b,T,C)
        pairs = sorted((sa+sb, i, j) for k, entries in aa.items()
                       for sa,i in entries for sb,j in bb.get(k+ell-11, []))
        for _, i, j in pairs[:24]:
            Z = flow(M, T, a[1][i], a[2][i], b[1][j], b[2][j])
            if Z is None:
                continue
            x = d*(h*a[0][i]-2*Z.sum(1))
            y = d*(2*Z.sum(0)-h*b[0][j])
            Z = d*Z
            w = list(map(int, np.r_[x, y, Z.ravel()]))
            # Check the original eleven coordinates, including the extra e_1.
            coords = np.r_[x+2*Z.sum(1), y-2*Z.sum(0)]
            coords[0] += 2*Z.sum()
            assert sum(w) == 11*q and all(0 <= z <= t for z,t in zip(w,caps))
            assert not np.any(coords % q) and Z.sum() == ell*q
            return ell, w, list(map(int,coords//q))
    return None  # Shortlists are not exhaustive; this is not an infeasibility result.

for q in (16, 32, 64, 256):
    stats = Counter()
    examples = {}
    for mode, caps in tables(q):
        for h in sorted({4, 8, 16, q}):
            ans = find(q, caps, h)
            if ans is not None:
                ell, w, quotients = ans
                stats[mode,h] += 1
                examples.setdefault(h, (mode,caps,ell,w,quotients,
                    prod(comb(t,z) for t,z in zip(caps,w))))
                break
        else:
            stats[mode,"unresolved"] += 1
            print("UNRESOLVED", q, mode, caps, flush=True)
    print("q =", q, "counts by (table class, first successful grid):", dict(stats))
    if examples:
        print("Finest grid needed; example (class, 41 caps, ell, 41 selected,"
              " coordinate sums / q, indexed choices for this witness):",
              max(examples), examples[max(examples)], flush=True)
```
