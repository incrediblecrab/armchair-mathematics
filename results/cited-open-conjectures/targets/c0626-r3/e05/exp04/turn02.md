```python
import itertools as it
import math
import time
from collections import Counter
import numpy as np

def run():
    start = time.monotonic()
    Y = np.indices((8,8,8)).reshape(3,-1)
    w = np.array([math.comb(7,j) for j in range(8)], dtype=np.int64)
    wy = w[Y].prod(axis=0)
    sy = Y.sum(axis=0)
    B = np.array([[(b >> j) & 1 for j in range(3)] for b in range(8)])
    even = ((B @ Y) % 2 == 0).astype(np.int64)
    base = np.zeros((25,2,8,8,8), dtype=np.int64)
    base[sy,0,*Y] = wy

    g = np.arange(1024, dtype=np.int16)
    u,v = g[:,None],g[None,:]
    add = ((u ^ v) & 512) | sum(((((u>>s)+(v>>s))&7)<<s) for s in (0,3,6))
    neg = (g&512) | sum((((-(g>>s))&7)<<s) for s in (0,3,6))
    def unpack(z):
        return ((z>>6)&7,(z>>3)&7,z&7,z>>9)

    unit = np.eye(3,dtype=int)
    a = np.array([1,1,0])
    # x -> x + v(1-sum(x)) fixes every e_i. For any lift A1 of 110,
    # v=(a-A1)/(1-sum(A1)) is even, so the linear part is invertible.
    # This normalizes A1=a and bijects the other lifts and all extra terms.
    # Each normalized matrix accounts for exactly 4^3 labelled matrices.
    for h in it.product(range(4),repeat=3):
        a1 = a+2*np.array(h)
        v0 = ((a-a1)*pow(int(1-a1.sum()),-1,8))%8
        assert np.all(v0%2 == 0) and np.array_equal((a1+v0*(1-a1.sum()))%8,a)
    # The affine short-coordinate map s -> s+1+sum(x) fixes the e_i
    # short bits and toggles b0,b1 only. Both target lengths are even.
    mult = 64*2
    core = Counter()
    stages = [0]*5
    maxima = [0]*5
    first_triple = None
    reps = 0

    for ds in it.product(range(4), repeat=6):
        A = np.column_stack((a, np.array([1,0,1])+2*np.array(ds[:3]),
                                np.array([1,1,1])+2*np.array(ds[3:])))
        # For selected image multiplicities Y, the unique basis
        # multiplicities giving long sum zero are X=(-A Y) mod 8.
        X = (-A @ Y)&7
        length = sy + X.sum(axis=0)
        weight = wy * w[X].prod(axis=0)
        n8,n24 = [even @ (weight*(length==t)) for t in (8,24)]
        for b in (0,2,4,6):
            reps += 1
            hit = (bool(n8[b]),bool(n24[b]))
            assert (n8[b],n24[b]) == (n8[b^3],n24[b^3])
            core[hit] += mult
            if any(hit):
                continue
            F = base.copy()
            for j in range(3):
                shift = (int(B[b,j]),*map(int,A[:,j]))
                for _ in range(7):
                    F[1:] += np.roll(F[:-1],shift,axis=(1,2,3,4))
            F = F.reshape(25,1024)
            assert F[8,0] == F[24,0] == 0 and F[24].sum() == math.comb(42,24)
            ok = [(F[8-j,neg]==0)&(F[24-j,neg]==0) for j in range(5)]
            V = np.flatnonzero(ok[1]).tolist()
            counts = [1,len(V),0,0,0]
            if V:
                sums = add[:,V]
                def rows(j):
                    p = np.packbits(ok[j][sums],axis=1,bitorder="little")
                    return [int.from_bytes(r.tobytes(),"little") for r in p]
                p2,p3,p4 = map(rows,(2,3,4))
                for i,z in enumerate(V):
                    bb = p2[z] & (-1<<i)
                    counts[2] += bb.bit_count()
                    while bb:
                        bit = bb & -bb
                        h = V[bit.bit_length()-1]
                        zh = int(add[z,h])
                        cc = bb & p2[h] & p3[zh]
                        bb ^= bit
                        counts[3] += cc.bit_count()
                        while cc:
                            bit = cc & -cc
                            c = V[bit.bit_length()-1]
                            if first_triple is None:
                                first_triple = (A.tolist(),B[b].tolist(),
                                                list(map(unpack,(z,h,c))))
                            dd = cc & p2[c] & p3[add[z,c]] & p3[add[h,c]] & p4[add[zh,c]]
                            cc ^= bit
                            if dd:
                                d = V[(dd & -dd).bit_length()-1]
                                R = list(map(unpack,(z,h,c,d)))
                                subsets = [(0,0)]
                                for term in (z,h,c,d):
                                    subsets += [(m+1,int(add[t,term])) for m,t in subsets]
                                cert = [sum(int(F[T-m,neg[t]]) for m,t in subsets)
                                        for T in (8,24)]
                                core_terms = [(tuple(unit[:,j])+(0,)) for j in range(3)]
                                core_terms += [tuple(A[:,j])+(int(B[b,j]),) for j in range(3)]
                                terms = [t for t in core_terms for _ in range(7)] + R
                                H = np.zeros_like(base)
                                H[0,0,0,0,0] = 1
                                for x,y,z0,s in terms:
                                    H[1:] += np.roll(H[:-1],(s,x,y,z0),axis=(1,2,3,4))
                                assert H[24].sum() == math.comb(46,24)
                                assert cert == [int(H[T,0,0,0,0]) for T in (8,24)] == [0,0]
                                print("CANDIDATE A rows",A.tolist(),"short bits",B[b].tolist(),
                                      "R (x,y,z,short)",R,"indexed N8,N24",cert)
                                return
            for j,n in enumerate(counts):
                stages[j] += mult*n
                maxima[j] = max(maxima[j],n)
    assert sum(core.values()) == reps*mult == 4**9*8
    print("invertible labelled cores by (hits 8,hits 24):",dict(core))
    print("representatives:",reps,"labelled core + unordered extension counts at depths 0..4:",
          stages,"max per core:",maxima)
    print("first surviving triple (A rows, b, R):",first_triple,
          "seconds:",round(time.monotonic()-start,2))

run()
```
