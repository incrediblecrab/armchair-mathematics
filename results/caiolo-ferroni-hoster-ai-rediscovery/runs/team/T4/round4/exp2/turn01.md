```python
from itertools import product, combinations
from collections import Counter, defaultdict
from fractions import Fraction as Q
import numpy as np
from scipy.optimize import linprog

edges = list(combinations(range(4), 2))
graphic = {}
for p in product(range(4), repeat=4):
    m = sum(1 << i for i,(v,w) in enumerate(edges) if p[v] == p[w])
    graphic[m] = 4 - len(set(p))
E = (1 << 13) - 1
rank, typ = {}, {}
for (g,rg), l, d in product(graphic.items(), [0,1,2,4,7], range(16)):
    rl = min(2,l.bit_count())
    m = g | (l << 6) | (d << 9)
    rank[m] = rg + rl + d.bit_count()
    typ[m] = (g.bit_count(), rl, d.bit_count())
levels = [[m for m in sorted(rank) if rank[m] == r] for r in range(10)]
print("N-flat counts:", list(map(len, levels)))

ends = {}
def under(x):
    v = np.zeros(16, dtype=np.int64)
    v[0] = 1
    for y,a in ends.items():
        if y & x == y:
            v += a
    return v

for r in range(1,5):
    bit = 1 << (r-1)
    for x in levels[r]:
        p = under(x)
        v = np.zeros(16, dtype=np.int64)
        v[bit:2*bit] = p[:bit]
        ends[x] = v

def gamma(f):
    h = f.copy()
    for i in [1,2,4,8,16]:
        for s in range(32):
            if s & i:
                h[s] -= h[s ^ i]
    return tuple(int(sum(h[31 ^ s] for s in range(16)
                         if not (s & (s << 1)) and s.bit_count() == k))
                 for k in range(3))

F = levels[5]
B = levels[6]+levels[7]
f5 = np.array([under(f) for f in F])
g0 = gamma(np.r_[under(E), f5.sum(axis=0)])
print("G0:", g0)
ftypes = sorted({typ[f] for f in F})
btypes = sorted({typ[b] for b in B})
Nf = [sum(typ[f]==t for f in F) for t in ftypes]
orbit = [btypes.index(typ[b]) for b in B]
delta, incidence, support = {}, {}, []
for i,b in enumerate(B):
    sub = [j for j,f in enumerate(F) if f & b == f]
    support.append(sum(1 << j for j in sub))
    o = orbit[i]
    counts = Counter(typ[F[j]] for j in sub)
    row = tuple(counts[t] for t in ftypes)
    if o in delta:
        assert row == incidence[o]
    else:
        delta[o] = gamma(np.r_[np.zeros(16, dtype=np.int64), under(b)-f5[sub].sum(axis=0)])
        incidence[o] = row
print("Orbit key=(number of K4 edges, U23 rank, free rank); multiplicity, Delta:")
for o,t in enumerate(btypes):
    print(t, orbit.count(o), delta[o])

n = len(B)
later = [0]*n
groupbits = [0]*len(btypes)
for i in range(n):
    groupbits[orbit[i]] |= 1 << i
    for j in range(i+1,n):
        ok = not (support[i] & support[j])
        assert ok == (rank[B[i] & B[j]] <= 4)
        if ok:
            later[i] |= 1 << j

hist = Counter({():1})
witness = {():()}
def record(ii, count):
    s = tuple(sorted(orbit[i] for i in ii))
    hist[s] += count
    witness.setdefault(s, tuple(B[i] for i in ii))

for i in range(n):
    record((i,),1)
    js = later[i]
    while js:
        q = js & -js
        j = q.bit_length()-1
        js ^= q
        record((i,j),1)
        ks = later[i] & later[j]
        for group in groupbits:
            kset = ks & group
            if kset:
                record((i,j,(kset & -kset).bit_length()-1), kset.bit_count())

def poly(s):
    return tuple(v + sum(delta[o][k] for o in s) for k,v in enumerate(g0))

for k in range(4):
    ss = [s for s in hist if len(s)==k]
    rows = []
    bad = 0
    for s in ss:
        a,b,c = poly(s)
        D = b*b-4*a*c
        rows.append((Q(D,b*b), D, s))
        if D < 0 or min(a,b,c) <= 0:
            bad += hist[s]
    margin,D,s = min(rows)
    print("k, labeled count, distinct G, failures, min raw D:", k,
          sum(hist[s] for s in ss), len({poly(s) for s in ss}), bad,
          min(z[1] for z in rows))
    print("  min normalized D:",margin,"G:",poly(s),"types:",
          [btypes[o] for o in s],"witness masks:", witness[s])

# A dual weight is per individual rank-five flat, constant on each orbit.
# The linprog fallback only proposes weights; every reported bound is rational.
A = [incidence[i] for i in range(len(btypes))]
def bound(v):
    baseline = sum(x*y for x,y in zip(g0,v))
    rhs = [sum(x*y for x,y in zip(delta[o],v)) for o in range(len(A))]
    w = max([Q(0)]+[Q(x,sum(row)) for x,row in zip(rhs,A)])
    if baseline+w*len(F) < 0:
        return baseline+w*len(F), ("uniform",w)
    res = linprog(Nf, A_ub=-np.array(A), b_ub=-np.array(rhs), bounds=(0,None),method="highs")
    assert res.success
    y = [max(Q(0),Q(float(x)).limit_denominator(100000)) for x in res.x]
    bump = max([Q(0)]+[(r-sum(m*z for m,z in zip(row,y)))/sum(row)
                        for r,row in zip(rhs,A)])
    y = [z+bump for z in y]
    assert all(sum(m*z for m,z in zip(row,y)) >= r for r,row in zip(rhs,A))
    return baseline+sum(m*z for m,z in zip(Nf,y)), [(t,z) for t,z in zip(ftypes,y) if z]

for u in [Q(-1,4),Q(-1,2),Q(-1,3),Q(-1),Q(-1,8),Q(-2)]:
    upper, cert = bound((u.denominator**2, u.numerator*u.denominator, u.numerator**2))
    print("cut",u,"upper bound for denominator^2 G(u):",upper,"weights:",cert)
for name,v in [("-a",(-1,0,0)),("-c",(0,0,-1))]:
    print(name,"upper bound and weights:",bound(v))
```
