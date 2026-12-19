```python
from collections import Counter
import numpy as np
from scipy.sparse import coo_matrix
from scipy.sparse.csgraph import maximum_flow

N, L, U = 28, 127, (1 << 28) - 1

def rot(x, j):
    return ((x << j) | (x >> (7-j))) & L

def translates(rows):
    return [sum(rot(rows[(y-s) % 4], j) << (7*y) for y in range(4))
            for s in range(4) for j in range(7)]

def signatures(Bt):
    # Process each omission coordinate once. A zero signature can never recover.
    w = {U: 1}
    for i in range(N):
        keep = sum(1 << t for t, b in enumerate(Bt) if not (b >> i & 1))
        v = w.copy()
        for T, c in w.items():
            R = T & keep
            if R:
                v[R] = v.get(R, 0) + c
        w = v
    star = 1 << (N - Bt[0].bit_count())
    assert all(sum(c for T,c in w.items() if T >> t & 1) == star
               for t in range(N))
    return w, star

def single_extra_cut(d, w, star):
    # Either every member has witnesses in multiple shift rows, or some member
    # has its witnesses in one row. In the latter branch, translate that row
    # to row 0: every signature in the family must meet the low seven bits.
    multi = sum(c for T,c in w.items()
                if sum(bool((T >> (7*y)) & L) for y in range(4)) >= 2)
    assert multi <= star

    # Enumerate S with row 0 full. Exactly these S can have a row-0 witness.
    z = np.arange(1 << 21, dtype=np.uint32)
    rows = [np.uint32(L)] + [(z >> (7*i)) & L for i in range(3)]
    T = np.zeros(len(z), dtype=np.uint32)
    for y in range(4):
        T |= np.where(rows[y] == L, rows[(y+d) % 4], np.uint32(0)) << (7*y)
    allowed, freq = np.unique(T[(T & L) != 0], return_counts=True)
    assert {int(t):int(c) for t,c in zip(allowed,freq)} == {
        t:c for t,c in w.items() if t & L}

    # Complement the 21 free coordinates. This sends every eligible outside
    # omission class member to a distinct pivot member, and their S-intersection
    # is exactly row 0. Use the resulting disjoint-signature arcs in the cut.
    use = ((T & L) != 0) & ((T & 1) == 0)
    out, inside = T[use], T[::-1][use]
    assert np.all((inside & 1) == 1) and np.all((out & inside) == 0)
    keys = np.unique((out.astype(np.uint64) << N) | inside)
    O, I = allowed[(allowed & 1) == 0], allowed[(allowed & 1) != 0]
    pw = np.array([w[int(t)] for t in O], dtype=np.int64)
    cw = np.array([w[int(t)] for t in I], dtype=np.int64)
    profit = int(pw.sum())
    assert profit == len(out) and int(cw.sum()) == star
    j = np.searchsorted(O, keys >> N)
    k = np.searchsorted(I, keys & U) + len(O)
    src, snk = len(O)+len(I), len(O)+len(I)+1
    r = np.r_[np.full(len(O),src), j, len(O)+np.arange(len(I))]
    c = np.r_[np.arange(len(O)), k, np.full(len(I),snk)]
    cap = np.r_[pw, np.full(len(j),profit+1), cw]
    g = coo_matrix((cap,(r,c)),shape=(snk+1,snk+1)).tocsr()
    flow = int(maximum_flow(g,src,snk).flow_value)
    # Saturating the source using only verified conflict arcs gives the exact
    # minimum cut even after adding every omitted disjointness arc.
    assert flow == profit
    print(" single-row branch: outside/inside classes", (len(O),len(I)),
          "verified conflict arcs",len(keys),"profit/mincut",(profit,flow),
          "multirow-only upper bound",multi,"unrestricted optimum",star,flush=True)

# These are the explicit positive reconstructions, not an identification
# of the undocumented fourteen. Put the full row at 0 and the partial row at d.
jobs = [(573440,"B",1,1),(573440,"B",1,2),
        (65536,"B",3,1),(65536,"B",3,2),
        (4480,"D",63,1),(4480,"D",63,2),
        (512,"D",31,1),(512,"D",31,2),
        (35,"D",63,0),(4,"D",31,0)]
for oldgain, kind, a, d in jobs:
    rows = [L,0,0,0]
    rows[d] = a
    if kind == "D":
        rows = [x ^ L for x in rows]
    Bt = translates(rows)
    w,star = signatures(Bt)
    hist = Counter()
    for T,c in w.items():
        hist[sum(bool((T >> (7*y)) & L) for y in range(4))] += c
    print("target", (kind,a,d),"old gain",oldgain,"star",star,
          "all nonempty signatures",len(w),"weight by number of witness rows",
          sorted(hist.items()),flush=True)
    if kind == "B" and a == 1:
        single_extra_cut(d,w,star)
```
