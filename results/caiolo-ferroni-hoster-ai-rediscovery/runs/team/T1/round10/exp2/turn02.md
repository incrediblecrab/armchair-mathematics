```python
from collections import Counter
from itertools import combinations, permutations
import numpy as np
import sympy as sp

n, r = 16, 12
N = 1 << n
masks = np.arange(N, dtype=np.int32)
size = np.array([s.bit_count() for s in range(N)], dtype=np.int16)
quad = np.array(list(combinations(range(n), 4)))
quadmask = (1 << quad).sum(axis=1)

def dual_ranks(p, cycle):
    pi = dict(zip(cycle, cycle[1:] + cycle[:1]))
    cells = [(i,j) for i in range(5) for j in range(5)
             if i == 0 or j == 0 or j == i or j == pi[i]]
    assert len(cells) == n
    xyz = np.array([(i,j,i*j) for i,j in cells], dtype=np.int64)
    diff = xyz[quad[:,1:]] - xyz[quad[:,0,None]]
    det = np.einsum("ij,ij->i", diff[:,0], np.cross(diff[:,1], diff[:,2]))
    bases = quadmask[det % p != 0]
    independent = np.zeros(N, dtype=bool)
    independent[(N-1) ^ bases] = True
    for e in range(n):
        v = independent.reshape(-1, 2, 1 << e)
        v[:,0] |= v[:,1]
    rank = np.where(independent, size, 0)
    for e in range(n):
        v = rank.reshape(-1, 2, 1 << e)
        np.maximum(v[:,0], v[:,1], out=v[:,1])
    match = sum(1 << k for k,(i,j) in enumerate(cells) if j == pi[i])
    return rank, match

def closures(rank):
    cl = masks.copy()
    for e in range(n):
        b = 1 << e
        cl |= (rank[masks | b] == rank).astype(np.int32) * b
    return cl

def flag_gamma(rank):
    cl = closures(rank)
    flat = cl == masks
    index = np.full(N, -1, dtype=np.int32)
    for k in range(r-1, -1, -1):
        ids = np.flatnonzero(flat & (rank == k))
        free = np.zeros((len(ids), n, 6), dtype=np.int64)
        forced = np.zeros_like(free)
        for e in range(n):
            b = 1 << e
            target = cl[ids | b]
            added = target ^ ids
            j = np.flatnonzero((added & -added) == b)
            if k == r-1:
                free[j,e,0] = forced[j,e,0] = 1
                continue
            h = index[target[j]]
            assert np.all(h >= 0)
            # A descent permits either comparison at the following step.
            if e:
                forced[j,e] = prefix[h,e-1]
            free[j,e] = forced[j,e]
            # An ascent forces the next comparison to be a descent. The
            # final comparison must itself be a descent (Theorem 4.9).
            if k < r-2 and e+1 < n:
                assert not suffix[h,e+1,-1].any()
                free[j,e,1:] += suffix[h,e+1,:-1]
        prefix = np.cumsum(free, axis=1)
        suffix = np.cumsum(forced[:,::-1], axis=1)[:,::-1]
        index[ids] = np.arange(len(ids), dtype=np.int32)
    return tuple(map(int, prefix[0,-1]))

# Rows at cap counts (14,1), (15,1), (14,2) from the flat recursion.
ref = (939,2739629,228524284,2899653574,7598274942,3273957274)
one4 = (938,2735557,228082716,2892703622,7576321534,3262773146)
one5 = (934,2719309,226352732,2866253870,7495584810,3223138458)
D4 = tuple(a-b for a,b in zip(ref,one4))
D5 = tuple(a-b for a,b in zip(ref,one5))
base = tuple(a+14*b+c for a,b,c in zip(ref,D4,D5))
print("G = base - (# four-point cap planes)*D4 - (# five-point cap planes)*D5")
print("base, D4, D5", base, D4, D5, flush=True)

counts = Counter()
rows = {}
for p in (5,7):
    for tail in permutations(range(1,5)):
        cycle = (0,) + tail
        du, match = dual_ranks(p, cycle)
        assert du[-1] == r
        pr = size-r+du[::-1]
        flat = closures(pr) == masks
        lines = masks[flat & (pr == 2) & (size >= 3)]
        planes = masks[flat & (pr == 3)]
        caps = planes[~((planes[:,None] & lines) == lines).any(axis=1)]
        u,v = (int(np.count_nonzero(size[caps] == k)) for k in (4,5))
        g = flag_gamma(du)
        expected = tuple(a-u*b-v*c for a,b,c in zip(base,D4,D5))
        assert g == expected, (p,cycle,u,v,g,expected)
        counts[p,u,v,int(pr[match])] += 1
        rows[p,tail] = g
    print("independent flag computation finished",p,flush=True)
print("multiplicities (field,cap4,cap5,matching rank)", sorted(counts.items()))

y = sp.symbols("y")
def isolate(g):
    P = sp.Poly(sum(c*(-y)**k for k,c in enumerate(g)), y)
    intervals = P.intervals(eps=sp.Rational(1,10**16))
    assert len(intervals) == 5 and all(m == 1 and a > 0 for (a,b),m in intervals)
    return [ab for ab,m in intervals]
boxes = {g:isolate(g) for g in set(rows.values())}
a = boxes[rows[5,(1,2,3,4)]]
b = boxes[rows[5,(1,2,4,3)]]
print("gamma root magnitudes in increasing order: (01234) compared to (01243)",
      ["<" if hi < lo2 else ">" if hi2 < lo else "undetermined"
       for (lo,hi),(lo2,hi2) in zip(a,b)])
```
