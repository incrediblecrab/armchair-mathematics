```python
from itertools import product, combinations_with_replacement
from math import comb, gcd
from collections import Counter
import numpy as np
import sympy as sp

def primitive(f):
    while f and not f[-1]:
        f.pop()
    if not f:
        return []
    g = gcd(*f)
    return [v // g for v in f]

def sturm(f):
    def chain(p):
        seq = [primitive(p[:]), primitive([i*p[i] for i in range(1, len(p))])]
        while seq[-1]:
            a, b = seq[-2][::], seq[-1]
            while len(a) >= len(b):
                t = a[-1] if b[-1] > 0 else -a[-1]
                h = len(a) - len(b)
                a = [abs(b[-1])*v for v in a]
                for i, v in enumerate(b):
                    a[h+i] -= t*v
                a = primitive(a)
            seq.append([-v for v in a])
        return seq[:-1]
    seq = chain(f)
    if len(seq[-1]) > 1:
        x = sp.Symbol("x")
        sf = sp.Poly.from_list(f[::-1], x).sqf_part()
        seq = chain(list(map(int, sf.all_coeffs()[::-1])))
    def variations(values):
        s = [v > 0 for v in values if v]
        return sum(a != b for a,b in zip(s,s[1:]))
    return (len(seq[0])-1,
            variations(q[-1]*(-1)**(len(q)-1) for q in seq),
            variations(q[0] for q in seq))

def setup(k, c, max_e=3):
    cap = tuple(2*k+v for v in c)
    rank = 4*k+sum(c)
    shape = tuple(v+1 for v in cap)
    grid = np.indices(shape, dtype=np.int16)
    r = np.full(shape, rank, dtype=np.int16)
    for mask in range(16):
        I = [i for i in range(4) if mask >> i & 1]
        v = (0 if not I else 2 if len(I)==1 else
             3 if len(I)==2 and mask!=12 else 4)
        rhs = k*v+sum(c[i] for i in I)
        for i in range(4):
            if i not in I:
                rhs = rhs+grid[i]
        r = np.minimum(r, rhs)
    flat = r < rank
    for i in range(4):
        s,t = [slice(None)]*4,[slice(None)]*4
        s[i],t[i] = slice(None,-1),slice(1,None)
        flat[tuple(s)] &= r[tuple(t)] > r[tuple(s)]
    a = np.argwhere(flat)
    a = a[np.argsort(r[tuple(a.T)], kind="stable")]
    ranks = r[tuple(a.T)]
    starts = list(map(int,np.searchsorted(ranks,range(rank+1))))
    layers = []
    for u in range(rank):
        lo,hi = starts[u:u+2]
        ok = (ranks[None,:] > u) & np.all(a[lo:hi,None,:] <= a[None,:,:], axis=2)
        ok[np.arange(hi-lo), np.arange(lo,hi)] = True
        row,b = np.nonzero(ok)
        idx = np.flatnonzero(np.r_[True, row[1:] != row[:-1]])
        assert len(idx)==hi-lo
        weights = []
        for i,h in enumerate(cap):
            by_e = []
            for e in range(max_e+1):
                W = np.array([[0 if t<s else 1 if t==h else comb(h+e-s,t-s)
                               for t in range(h+1)] for s in range(h+1)],dtype=np.int64)
                by_e.append(W[a[lo+row,i],a[b,i]])
            weights.append(by_e)
        layers.append((idx,b,weights))
    # Every coefficient is <= 2^rank times the number of maximal chains,
    # by Thm 4.9 and the descent labeling. The latter is <= n^rank.
    n = sum(cap)+4*max_e
    bits = 2+rank*(1+n.bit_length())
    Z = 1 << bits
    G = [(Z**(j+1)-1)//(Z-1) for j in range(rank+1)]
    def solve(e, Rs):
        W = [(w[0][e[0]]*w[1][e[1]]*w[2][e[2]]*w[3][e[3]]).astype(object)
             for _,_,w in layers]
        out = {}
        for R in Rs:
            H = np.zeros(len(a), dtype=object)
            scaled = np.zeros(len(a), dtype=object)
            for u in reversed(range(R)):
                lo,hi = starts[u:u+2]
                for v in range(u+1,R):
                    sl = slice(starts[v],starts[v+1])
                    j = v-u
                    scaled[sl] = H[sl] * ((-1)**(j+1)*G[j])
                # The actual full-set top contributes (-1)^(D+1) G[D-1]
                # after combining its summand with (-x)^D.
                D = R-u
                idx,b,_ = layers[u]
                H[lo:hi] = ((-1)**(D+1)*G[D-1] +
                            np.add.reduceat(W[u]*scaled[b], idx))
            value = int(H[0])
            assert value > 0
            f = [(value >> (bits*i)) & (Z-1) for i in range(R)]
            assert value >> (bits*R) == 0 and f == f[::-1] and f[0]>0
            out[R] = f
        return out
    return solve, tuple(np.diff(starts).tolist())+(1,)

def run(k,c,es,Rs,examples):
    solve, counts = setup(k,c)
    print("k,c, intrinsic flat types by rank:", k,c,counts,flush=True)
    stats = Counter()
    for e in es:
        for R,f in solve(e,Rs).items():
            cert = sturm(f)
            stats[R,cert] += 1
            if (e,R) in examples:
                print("example k,c,e,R; H ascending; (sqf degree,V(-inf),V(0)):",
                      k,c,e,R,f,cert,flush=True)
            if cert[1]-cert[2] != cert[0]:
                print("DEFICIT", k,c,e,R,f,cert,flush=True)
                return
    print("exact histogram", sorted(stats.items()),flush=True)

zero = (0,0,0,0)
run(1,zero,[zero],[4],{(zero,4)})
pairs = list(combinations_with_replacement(range(4),2))
reps = [a+b for a in pairs for b in pairs]
for k in (2,3):
    run(k,zero,reps,range(3*k+1,4*k+1),{(zero,4*k),((0,3,1,2),4*k)})
for k,c,e in [(2,(0,2,1,2),(3,0,2,1)),(3,(1,0,2,1),(0,3,1,2))]:
    R = 4*k+sum(c)
    run(k,c,[e],range(3*k+1,R+1),{(e,R)})
```
