```python
from itertools import combinations
from math import comb
import numpy as np
from scipy.sparse import coo_matrix
from scipy.sparse.csgraph import maximum_flow, breadth_first_order

jobs = [
    (573440, (0,1,0,127)), (573440, (0,0,1,127)),
    (65536, (0,3,0,127)), (65536, (0,0,3,127)),
    (4480, (0,127,1,127)), (4480, (0,1,127,127)),
    (512, (0,127,3,127)), (512, (0,3,127,127)),
    (35, (1,127,127,127)), (4, (3,127,127,127)),
]

def rot(a,j):
    return ((a << j) | (a >> (7-j))) & 127

def solve(r):
    F = {i for i,a in enumerate(r) if a == 127}
    h = next(i for i,a in enumerate(r) if 0 < a < 127)
    P = r[h]
    p = P.bit_count()
    free = sorted(set(range(4)) - F)
    bits = 7*len(free)
    star = 1 << (bits-p)
    tr = [sum(rot(r[(i-s)%4],j) << (7*i) for i in range(4))
          for s in range(4) for j in range(7)]

    # Include every nonempty signature, without a satellite threshold.
    w = {(1 << 28)-1: 1}
    for i in range(28):
        k = sum(1 << t for t,b in enumerate(tr) if not (b >> i & 1))
        v = w.copy()
        for T,c in w.items():
            R = T & k
            if R:
                v[R] = v.get(R,0) + c
        w = v
    assert sum(c for t,c in w.items() if t & 1) == star

    # Either every S has more than |F| full rows, or one S pins its
    # exact set of |F| full rows. Translate that set to F. Every witness
    # of the pinned S uses precisely F, so every family signature meets J.
    other_bound = sum(comb(4,i)*127**(4-i) for i in range(len(F)+1,5))
    assert other_bound < star
    J = sum(127 << (7*s) for s in range(4) if {(i+s)%4 for i in F} == F)

    z = np.arange(1 << bits, dtype=np.uint32)
    rows = {y:(z >> (7*i)) & 127 for i,y in enumerate(free)}
    T = np.zeros(len(z),dtype=np.uint32)
    lut = np.array([sum(1 << j for j in range(7) if x & rot(P,j) == rot(P,j))
                    for x in range(128)],dtype=np.uint32)
    for s in range(4):
        part = (h+s)%4
        sig = lut[rows[part]] if part in rows else np.uint32(lut[127])
        for y in F:
            u = (y+s)%4
            if u in rows:
                sig = np.where(rows[u] == 127,sig,np.uint32(0))
        T |= sig << (7*s)
    E = (T & J) != 0
    sig,cnt = np.unique(T[E],return_counts=True)
    assert dict(zip(map(int,sig),map(int,cnt))) == {t:c for t,c in w.items() if t&J}
    I,O = sig[(sig&1)!=0],sig[(sig&1)==0]
    iw,ow = cnt[(sig&1)!=0],cnt[(sig&1)==0]
    assert int(iw.sum()) == star
    profit = int(ow.sum())

    # Branch certificate. Each cell has one pivot member. Construct the
    # other 1 or 3 members explicitly, and check true conflicts between
    # every two members of every cell using all 28 translates.
    labels = ([1]*7 if p == 1 else [1,2,1,2,1,2,3])*len(free)
    code = [sum(((x & a).bit_count()%2) << i for i,x in enumerate(labels))
            for a in range(1 << p)]
    base = z[(T&1)!=0]
    assert len(base) == star
    cell = [T[base^c] for c in code]
    assert len(set(code)) == 1 << p
    assert all(not np.any(x&1) for x in cell[1:])
    for x,y in combinations(cell,2):
        assert not np.any(x&y)
    # Distinct cells cannot overlap: the code is linear and has exactly
    # one pivot member per coset. The weight check also covers every class.
    allout = np.concatenate([x[(x&J)!=0] for x in cell[1:]])
    s,c = np.unique(allout,return_counts=True)
    assert np.array_equal(s,O) and np.array_equal(c,ow)
    load = sum(((x&J)!=0).astype(np.int8) for x in cell[1:])
    hist = np.bincount(load,minlength=1 << p).tolist()

    if p == 1:
        # Send one unit along the verified disjointness arc for each
        # eligible outside member to its cell's pivot. This is a feasible
        # integral flow equal to the full source capacity.
        cutinfo = ("profit=mincut",profit)
    else:
        # Full closure at the anchored root, including every disjoint
        # outside-inside pair. Run the first explicit binary split too.
        a,b = len(O),len(I)
        src,snk = a+b,a+b+1
        rr,cc = [],[]
        for start in range(0,a,64):
            j,k = np.nonzero((O[start:start+64,None] & I[None,:]) == 0)
            rr.append((j+start).astype(np.int32))
            cc.append((k+a).astype(np.int32))
        rr,cc = np.concatenate(rr),np.concatenate(cc)
        re = np.r_[rr,np.full(a,src),a+np.arange(b)]
        ce = np.r_[cc,np.arange(a),np.full(b,snk)]
        cap = np.r_[np.full(len(rr),profit+1,dtype=np.int32),ow,iw]
        def cut(ban=None):
            cap1 = cap.copy()
            if ban is not None:
                cap1[len(rr)+ban] = 0
            g = coo_matrix((cap1,(re,ce)),shape=(snk+1,snk+1)).tocsr()
            f = maximum_flow(g,src,snk)
            gain = profit-(int(ow[ban]) if ban is not None else 0)-int(f.flow_value)
            residual = g-f.flow
            residual.eliminate_zeros()
            reach = breadth_first_order(residual,src,directed=True,return_predecessors=False)
            sel = reach[reach<a]
            return gain,sel
        gain,sel = cut()
        if gain > 0:
            chosen = np.sort(O[sel])
            pair = None
            for x,y in combinations(cell[1:],2):
                k = np.flatnonzero(np.isin(x,chosen) & np.isin(y,chosen))
                if len(k):
                    pair = (int(x[k[0]]),int(y[k[0]]))
                    break
            assert pair is not None and not (pair[0]&pair[1])
            child = tuple(cut(int(np.searchsorted(O,u)))[0] for u in pair)
            cutinfo = ("relaxed gain",gain,"split",pair,"child gains",child)
        else:
            cutinfo = ("relaxed gain",gain)

    # Simultaneous certificate for the remaining branches: whenever two
    # allowed outside signatures occupy one cell, branch on forbidding
    # either endpoint. At every leaf, at most one eligible outside member
    # per cell remains. Its unit of profit flows to that cell's distinct
    # pivot member along a verified conflict arc. Thus all leaf min-cuts
    # equal their source capacity, without enumerating equivalent leaves.
    print("B",r,"global classes",len(w),"other branch <=",other_bound,
          "anchored (outside,inside)",(len(O),len(I)),cutinfo,
          "cells by outside load",hist,"exact max",star,flush=True)

for _,r in jobs:
    solve(r)
```
