```python
from itertools import combinations
from math import comb
import numpy as np
from scipy.sparse import csr_matrix
import sympy as sp

lines = sorted({tuple(sorted((i, j, i ^ j))) for i, j in combinations(range(1, 8), 2)})
pencil = [L for L in lines if 1 in L]
triangle = next(list(c) for c in combinations(lines, 3) if not set.intersection(*map(set, c)))
print("distinguished lines:", pencil, triangle, flush=True)

def rank_grid(dist):
    ordered = dist + [L for L in lines if L not in dist]
    T = [sum(1 << (i-1) for i in L) for L in ordered]
    shape = (4,)*7
    n = np.indices(shape, dtype=np.int16)
    rank = np.full(shape, 7, dtype=np.int16)
    for S in range(128):
        cost = np.full(shape, S.bit_count(), dtype=np.int16)
        for j in range(7):
            if T[j] & ~S:
                cost += n[j]
        np.minimum(rank, cost, out=rank)
    return rank

def flag_engine(grid, b):
    cap = [3]*3 + [min(3,b)]*4
    rank = grid[tuple(slice(k+1) for k in cap)]
    flat = np.ones(rank.shape, dtype=bool)
    for j in range(7):
        left, right = [slice(None)]*7, [slice(None)]*7
        left[j], right[j] = slice(None,-1), slice(1,None)
        flat[tuple(left)] &= rank[tuple(left)] < rank[tuple(right)]
    levels = [np.argwhere(flat & (rank == r)) for r in range(8)]
    assert len(levels[7]) == len(levels[0]) == 1
    edges = {}
    for r in range(2,8):
        for j in range(1,r):
            up, lo = levels[r], levels[j]
            i, k = np.nonzero((up[:,None,:] >= lo[None,:,:]).all(axis=2))
            edges[r,j] = i, k, up[i], lo[k]

    def gamma(a):
        sizes = [a]*3 + [b]*4
        tables = []
        signed = np.ones(rank.shape, dtype=np.int64)
        for j, (m,c) in enumerate(zip(sizes,cap)):
            actual = [*range(c), m]
            tables.append(np.array([[comb(v,w) for w in actual] for v in actual], dtype=np.int64))
            alt = [(-1)**k * comb(m,k) for k in range(c)]
            alt.append(-sum(alt))  # signed sum of occupancies c through m
            shape = [1]*7
            shape[j] = c+1
            signed *= np.array(alt, dtype=np.int64).reshape(shape)

        # For a fixed upper flat, column s counts chains with interior rank mask s.
        dp = {}
        for r in range(1,8):
            dp[r] = np.ones((len(levels[r]), 1 << (r-1)), dtype=np.int64)
            for j in range(1,r):
                i, k, up, lo = edges[r,j]
                w = np.ones(len(i), dtype=np.int64)
                for d in range(7):
                    w *= tables[d][up[:,d],lo[:,d]]
                M = csr_matrix((w,(i,k)), shape=(len(levels[r]),len(levels[j])))
                dp[r][:,1<<(j-1):1<<j] = M @ dp[j]
        # At a<=10 there are <=50 labels; any rank-selected flag extends to
        # a maximal flag, and maximal flags number at most 50**7.
        h = list(map(int,dp[7][0]))
        assert h[1] == sum(sizes) and h[2] == comb(sum(sizes),2)
        for j in range(6):
            for m in range(64):
                if m & (1<<j):
                    h[m] -= h[m ^ (1<<j)]
        g = [0]*4
        for s in range(32):
            if not (s & (s<<1)):
                g[s.bit_count()] += h[63^s]
        assert min(h) >= 0 and g[0] == -int(signed[rank == 7].sum())
        return tuple(g)
    return gamma

u = sp.symbols("u")  # a-3
U = sp.Poly(u,u,domain=sp.QQ)
basis = [U**0]
for k in range(6):
    basis.append((basis[-1]*(U-k)).mul_ground(sp.Rational(1,k+1)))

def sturm_nonnegative(poly):
    _, z = poly.clear_denoms(convert=True)
    p = z.sqf_part()
    if p.degree() < 1:
        return (0,0), []
    seq = [p, p.diff()]
    while seq[-1].degree() > 0:
        q = seq[-1]
        rem = -seq[-2].prem(q if q.LC() > 0 else -q)
        assert not rem.is_zero
        seq.append(rem.primitive()[1])
    def variations(values):
        s = [sp.sign(v) for v in values if v != 0]
        return sum(i != j for i,j in zip(s,s[1:]))
    v = variations([q.eval(0) for q in seq]), variations([q.LC() for q in seq])
    intervals = p.intervals(inf=0,eps=sp.Rational(1,4)) if v[0]!=v[1] or p.eval(0)==0 else []
    return v, intervals

fits, allrows = {}, []
for name, dist in [('P',pencil),('T',triangle)]:
    grid = rank_grid(dist)
    print(name, "rank of three full blocks", int(grid[(3,3,3,0,0,0,0)]), flush=True)
    for b in (1,2,3,5):
        compute = flag_engine(grid,b)
        data = [compute(a) for a in range(3,11)]
        rows, diffs = [], data[:7]
        for k in range(7):
            rows.append(diffs[0])
            diffs = [tuple(y-x for x,y in zip(v,w)) for v,w in zip(diffs,diffs[1:])]
        fit = tuple(sum((rows[k][i]*basis[k] for k in range(7)),0*U) for i in range(4))
        assert tuple(q.eval(7) for q in fit) == data[7]
        fits[name,b] = fit
        allrows.extend(row for row in rows if any(row))
        A,B,C,D = fit
        disc = B**2*C**2 - 4*A*C**3 - 4*B**3*D - 27*A**2*D**2 + 18*A*B*C*D
        print(name,b,"Newton rows",rows,flush=True)
        for label,poly in [('disc',disc),('cubic lead',D)]:
            v, iv = sturm_nonnegative(poly)
            print(label,"degree",poly.degree(),"at a=3",poly.eval(0),
                  "Sturm V(0+),V(inf)",v,"nonnegative isolators",iv,flush=True)
            test = {0}
            for (l,r),mult in iv:
                test.update(range(max(0,int(sp.floor(l))-1),int(sp.ceiling(r))+2))
            print("nonpositive integer witnesses (a,value)",
                  [(k+3,poly.eval(k)) for k in sorted(test) if poly.eval(k)<=0],flush=True)

for b in (1,2,3,5):
    print("P-T factorizations, b =",b,
          [sp.factor((x-y).as_expr()) for x,y in zip(fits['P',b],fits['T',b])],flush=True)
for t in [-8,-4,-2,-1]+[-sp.Rational(1,2**k) for k in range(1,8)]+[0]:
    vals = [sum(c*t**i for i,c in enumerate(row)) for row in allrows]
    print("Newton-row evaluations", t, "min",min(vals),"max",max(vals))
```
