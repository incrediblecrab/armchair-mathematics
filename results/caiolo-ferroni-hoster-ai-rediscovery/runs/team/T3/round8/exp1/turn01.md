```python
from collections import Counter
from fractions import Fraction
from itertools import product
import numpy as np

pts = list(product(range(3), repeat=2))
forms = [(1, 0), (0, 1), (1, 1), (1, -1)]
units = [(0, 0), (1, 0), (0, 1), (1, 1)]
cols = [tuple(int((a*x+b*y) % 3 == c) for x,y in pts)
        for a,b in forms for c in range(3)]
cols += [tuple(int(v == u) for v in pts) for u in units]

def subset_ranks(p):
    # For p=1009 these are rational ranks: every k-minor has
    # absolute value <= (sqrt(3))^k <= (sqrt(3))^9 < 1009.
    inv = [0] + [pow(i, -1, p) for i in range(1, p)]
    ans = np.zeros(1 << len(cols), dtype=np.int16)
    basis = [None]*9
    def visit(start, mask, rank):
        ans[mask] = rank
        for i in range(start, len(cols)):
            v = cols[i]
            inserted = None
            if rank < 9:
                for j in range(9):
                    a = v[j]
                    if not a:
                        continue
                    w = basis[j]
                    if w is None:
                        basis[j] = tuple(x*inv[a] % p for x in v)
                        inserted = j
                        break
                    v = tuple((x-a*y) % p for x,y in zip(v,w))
            visit(i+1, mask | (1 << i), rank + (inserted is not None))
            if inserted is not None:
                basis[inserted] = None
    visit(0, 0, 0)
    return ans

Q, F = subset_ranks(1009), subset_ranks(3)
L = (1 << 12)-1
assert (Q[L], F[L], Q[-1], F[-1]) == (9,6,9,9)
assert all(F[L | (1 << i)] == 7 for i in range(12,16))
assert all((Q[L ^ (7 << i)], F[L ^ (7 << i)]) == (7,6)
           for i in range(0,12,3))
assert np.all(Q >= F)
print("rational-minus-ternary subset rank histogram",
      dict(sorted(Counter(map(int,Q-F)).items())), flush=True)

def flag_counts(rr, maxrank):
    n = len(rr).bit_length()-1
    masks = np.arange(len(rr), dtype=np.int32)
    flat = np.ones(len(rr), dtype=bool)
    for i in range(n):
        bit = 1 << i
        flat &= ((masks & bit) != 0) | (rr[masks | bit] > rr)
    levels = [np.flatnonzero(flat & (rr == j)) for j in range(1,maxrank)]
    counts = [0]*(1 << len(levels))
    counts[0] = 1
    # z[X] counts chains of the prefix ranks contained in X. At fixed
    # higher endpoint only strict inclusions occur. Every flag of given
    # ranks refines to a saturated flag, so 16P7 bounds all int64 sums.
    def extend(start, prefix, z):
        for j in range(start, len(levels)):
            ends = levels[j]
            m = prefix | (1 << j)
            v = z[ends]
            counts[m] = int(v.sum())
            if j+1 < len(levels):
                h = np.zeros(len(rr), dtype=np.int64)
                h[ends] = v
                for i in range(n):
                    t = h.reshape(-1, 2, 1 << i)
                    t[:,1,:] += t[:,0,:]
                extend(j+1, m, h)
    extend(0, 0, np.ones(len(rr), dtype=np.int64))
    return counts

def gamma(flags, r):
    N = 1 << (r-1)
    h = flags[:N]
    for j in range(r-1):
        bit = 1 << j
        for m in range(N):
            if m & bit:
                h[m] -= h[m ^ bit]
    assert min(h) >= 0
    g = [0]*4
    for s in range(N//2):
        if not (s & (s << 1)):
            g[s.bit_count()] += h[N-1-s]
    return tuple(g)

def stats(g):
    a,b,c,d = g
    D = b*b*c*c - 4*a*c**3 - 4*d*b**3 - 27*a*a*d*d + 18*a*b*c*d
    return (g, D, Fraction(D, (a*d)**2))

names = ["none"] + [f"L{i}" for i in range(12)] + [f"C{i}" for i in range(4)]
delmasks = [0] + [1 << i for i in range(12)] + [7 << (3*i) for i in range(4)]
bench = Fraction(416108675206865691753305, 43218951757266042081)
rows = {}
rawrank = Counter()
for u in (3,4):
    for name,deletion in zip(names,delmasks):
        E = ((1 << (12+u))-1) ^ deletion
        ids = np.array([0], dtype=np.int32)
        for i in range(16):
            if E & (1 << i):
                ids = np.concatenate((ids,ids | (1 << i)))
        rq, rf = Q[ids], F[ids]
        rawrank[u, name[0], int(rq[-1]), int(rf[-1])] += 1
        cap = min(8, int(rq[-1]), int(rf[-1]))
        fq, ff = flag_counts(rq,cap), flag_counts(rf,cap)
        sign = np.fromiter(((-1)**m.bit_count() for m in range(len(ids))),
                           dtype=np.int8, count=len(ids))
        for r in range(7,cap+1):
            q, f = stats(gamma(fq,r)), stats(gamma(ff,r))
            for z,rr in ((q,rq),(f,rf)):
                assert z[0][0] == (-1)**r * int(sign[rr >= r].sum())
                if z[1] <= 0 or min(z[0]) <= 0:
                    print("inspect",u,name,r,z,flush=True)
            rows[u,name,r] = (q,f)
print("untruncated ranks (units,deletion type,Q,F3):", sorted(rawrank.items()))
for r in (7,8):
    keys = [k for k in rows if k[-1] == r]
    if not keys:
        continue
    for i,field in enumerate(("Q","F3")):
        best = min(keys, key=lambda k: rows[k][i][2])
        lowD = min(keys, key=lambda k: rows[k][i][1])
        print("rank",r,field,"distinct cubics",len({rows[k][i][0] for k in keys}),
              "min D", rows[lowD][i][1], "at",lowD,
              "min score cases",[k for k in keys if rows[k][i][2]==rows[best][i][2]],
              "matched (gamma,D,score) Q,F3",rows[best])
    for typ in ("n","L","C"):
        ks = [k for k in keys if k[1][0]==typ]
        print("rank",r,typ,"N",len(ks),
              "F3 score <,=,> Q",
              [sum((rows[k][1][2]>rows[k][0][2])-(rows[k][1][2]<rows[k][0][2]) == s
                   for k in ks) for s in (-1,0,1)],
              "F3 lower D",sum(rows[k][1][1]<rows[k][0][1] for k in ks),
              "F3 beats benchmark",sum(rows[k][1][2]<bench for k in ks),
              "F3 beats both",sum(rows[k][1][2]<min(bench,rows[k][0][2]) for k in ks))
    gs = [z[0] for k in keys for z in rows[k]]
    neg, pos = [], []
    for m in (1,2,3,4,5,6,8,10,12,16,20,24,32,48,64,96,128,256):
        vals = [a*m**3-b*m*m+c*m-d for a,b,c,d in gs]
        if max(vals)<0: neg.append((m,-max(vals)))
        if min(vals)>0: pos.append((m,min(vals)))
    pairs = [(m,n,margin1,margin2) for m,margin1 in neg for n,margin2 in pos if m>n]
    if pairs:
        print("common sign certificate (m,n,min -m^3 G(-1/m),min n^3 G(-1/n))",
              min(pairs,key=lambda v:(v[0],v[1])))
print("field instances",2*len(rows),"nonpositive D",
      sum(z[1]<=0 for pair in rows.values() for z in pair),"nonpositive gamma entry",
      sum(min(z[0])<=0 for pair in rows.values() for z in pair))
```
