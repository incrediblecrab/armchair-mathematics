```python
from itertools import permutations
from collections import Counter
from math import comb, prod
from fractions import Fraction
import numpy as np

lines = [frozenset((i, (i+1) % 7, (i+3) % 7)) for i in range(7)]
choices = {"concurrent": {0, 4, 6}, "triangle": {0, 1, 2}}
aut = []
for p in permutations(range(7)):
    images = [frozenset(p[i] for i in L) for L in lines]
    if all(L in lines for L in images):
        aut.append(tuple(lines.index(L) for L in images))
assert len(aut) == 168

# No matching uses more than three elements from one class: digit 3
# therefore means "full", regardless of the actual multiplicity >= 3.
raw = np.indices((4,)*7, dtype=np.int16).reshape(7, -1).T.copy()
rank = np.full(len(raw), 7, dtype=np.int64)
for mask in range(128):
    inside = [i for i in range(7) if mask >> i & 1]
    outside = [i for i in range(7) if not (mask >> i & 1)]
    cut = len(frozenset().union(*(lines[i] for i in inside)))
    rank = np.minimum(rank, cut + raw[:, outside].sum(axis=1))
isflat = np.ones(len(raw), dtype=bool)
for i in range(7):
    ix = np.flatnonzero(raw[:, i] < 3)
    isflat[ix] &= rank[ix + 4**(6-i)] > rank[ix]
F, R = raw[isflat], rank[isflat]
types = list(map(tuple, F.tolist()))
index = {s: i for i, s in enumerate(types)}
print("flat types by rank:", np.bincount(R).tolist(), flush=True)

def build(D):
    group = [p for p in aut if {p[i] for i in D} == D]
    orbit = [-1]*len(F)
    reps = []
    for i in sorted(range(len(F)), key=lambda i: -int(R[i])):
        if orbit[i] >= 0:
            continue
        j, s = len(reps), types[i]
        reps.append(i)
        for p in group:
            orbit[index[tuple(s[k] for k in p)]] = j
    exps, expindex, edges = [], {}, []
    rr = [int(R[i]) for i in reps]
    for j, i in enumerate(reps):
        s = types[i]
        counts = Counter()
        for k in np.flatnonzero((R > R[i]) & (F >= F[i]).all(axis=1)):
            t, e = types[k], [0]*6
            for h, (lo, hi) in enumerate(zip(s, t)):
                # Nontrivial weights: m, binom(m,2), or m-1.
                if lo < hi < 3:
                    e[(0 if h in D else 3) + hi-1+lo] += 1
            e = tuple(e)
            if e not in expindex:
                expindex[e] = len(exps)
                exps.append(e)
            counts[orbit[k], expindex[e]] += 1
        edges.append([(k, w, n, rr[k]-rr[j]) for (k, w), n in counts.items()])
    assert types[reps[-1]] == (0,)*7 and types[reps[0]] == (3,)*7

    def direct(a, b, check=False):
        bases = (a, comb(a, 2), a-1, b, comb(b, 2), b-1)
        weights = [prod(v**n for v, n in zip(bases, e)) for e in exps]
        def H(x):
            Q = [(-1)**d * sum(x**i for i in range(d+1)) for d in range(8)]
            C = [(-x)**d for d in range(8)]
            h = []
            for r, es in zip(rr, edges):
                h.append(C[7-r] - sum(n*weights[w]*Q[d]*h[k] for k,w,n,d in es))
            return h[-1]
        g0, g3 = H(0), -H(-1)
        A, B = H(1)-64*g0-g3, H(-2)-g0+8*g3
        g1, rem = divmod(A-B, 18)
        assert not rem
        g2, rem = divmod(A-16*g1, 4)
        assert not rem
        g = (g0, g1, g2, g3)
        if check:
            assert H(3) == sum(c*3**i*4**(6-2*i) for i,c in enumerate(g))
        return g
    return direct, len(group), len(reps)

def delta(v):
    v = list(v)
    out = []
    while v:
        out.append(v[0])
        v = [y-x for x,y in zip(v,v[1:])]
    return out

def diff2(rows):
    return list(map(list, zip(*(delta(col) for col in zip(*(delta(r) for r in rows))))))

def extend(coeff, n):
    d = list(coeff)
    vals = []
    for _ in range(n):
        vals.append(d[0])
        for i in range(len(d)-1):
            d[i] += d[i+1]
    return vals

def extend2(table, n):
    cols = zip(*(extend(row,n) for row in table))
    return list(zip(*(extend(col,n) for col in cols)))

def disc(g):
    d,c,b,a = g
    return b*b*c*c - 4*a*c**3 - 4*b**3*d - 27*a*a*d*d + 18*a*b*c*d

def summary(table):
    nz = [(i,j,v) for i,row in enumerate(table) for j,v in enumerate(row) if v]
    if not nz:
        return "zero polynomial"
    return dict(pos=sum(v>0 for i,j,v in nz), neg=sum(v<0 for i,j,v in nz),
                degrees=(max(i for i,j,v in nz), max(j for i,j,v in nz),
                         max(i+j for i,j,v in nz)),
                least_nonzero=min(v for i,j,v in nz), constant=table[0][0])

models = {}
for name,D in choices.items():
    direct, order, nrep = build(D)
    triple_rank = int(rank[sum(3*4**(6-i) for i in D)])
    assert triple_rank == (7 if name == "concurrent" else 6)
    print(name, "triple rank, stabilizer order, flat orbits:", triple_rank,order,nrep,flush=True)
    samples = [[direct(a,b) for b in range(3,12)] for a in range(3,10)]
    coeff = [diff2([[g[k] for g in row] for row in samples]) for k in range(4)]
    models[name] = coeff
    grid = [extend2(t,126) for t in coeff]
    def at(a,b):
        return tuple(t[a-3][b-3] for t in grid)
    for a,b in [(3,3),(4,3),(3,4),(17,23),(128,3),(3,128),(128,128)]:
        g = direct(a,b,check=True)
        assert g == at(a,b)
        print(name,(a,b),"Gamma",g,"D",disc(g))
    ds, first_bad, minimum = [], None, None
    for a in range(3,129):
        row = []
        for b in range(3,129):
            g = at(a,b)
            d = disc(g)
            row.append(d)
            if (d <= 0 or min(g) <= 0) and first_bad is None:
                first_bad = a,b
            if minimum is None or d < minimum[0]:
                minimum = (d,a,b)
        ds.append(row)
    print(name,"positive discriminants:",sum(v>0 for row in ds for v in row),
          "of",126**2,"minimum (D,a,b):",minimum)
    if first_bad is not None:
        g = direct(*first_bad,check=True)
        print("DIRECT exceptional case:",name,first_bad,g,disc(g))
    # Disc is quartic in the gamma coefficients: bidegree <= (24,32).
    dc = diff2([row[:34] for row in ds[:26]])
    assert not any(dc[25]) and not any(row[33] for row in dc)
    print(name,"D Newton certificate:",summary(dc))
    print(name,"Gamma Newton summaries:",[summary(t) for t in coeff])
    # Look for a shorter certificate using common rational root separators.
    barriers = [Fraction(-k) for k in (3,2,1)] + [Fraction(-1,k) for k in
                (2,3,4,5,6,8,10,12,16,20,24,32,40,64,100,128,256)]
    signs = []
    for z in barriers:
        p,q = z.numerator,z.denominator
        t = [[sum(coeff[k][i][j]*p**k*q**(3-k) for k in range(4))
              for j in range(9)] for i in range(7)]
        vals = [v for row in t for v in row]
        sign = 1 if min(vals)>=0 and t[0][0]>0 else -1 if max(vals)<=0 and t[0][0]<0 else 0
        if sign:
            signs.append((z,sign,summary([[sign*v for v in row] for row in t])))
    pair = next(((l,h) for l in signs for h in signs if l[1]==1 and h[1]==-1 and l[0]<h[0]),None)
    print(name,"all-parameter separators (z,sign,oriented Newton certificate):",pair,flush=True)

# Factor the orbit effect itself; zero on the diagonal is a necessary check.
import sympy as sp
a,b = sp.symbols("a b")
basis = lambda x,i: prod(x-3-h for h in range(i))/sp.Integer(sp.factorial(i))
for k in range(4):
    T,C = models["triangle"][k],models["concurrent"][k]
    P = sp.factor(sum((T[i][j]-C[i][j])*basis(a,i)*basis(b,j)
                      for i in range(7) for j in range(9)))
    assert sp.expand(P.subs(b,a)) == 0
    print("triangle minus concurrent, gamma",k,":",P)
```
