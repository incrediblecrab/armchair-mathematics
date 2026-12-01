```python
from itertools import combinations, product
from math import comb, prod
from collections import Counter
from fractions import Fraction
from functools import cache
import numpy as np
import sympy as sp

five = list(combinations(range(9), 5))
eligible = [q for q in five if sum(q) % 9 == 0]
T = [q for q in eligible if 0 in q]
A = [q for q in eligible if 0 not in q]
assert (len(T), len(A)) == (8, 6)
assert all(len(set(q) & set(v)) <= 3 for q, v in combinations(eligible, 2))
print("Single-defect seed representatives:", T[0], A[0], flush=True)

def seed(left, right):
    def marked_size(t):
        return {"N": 0, "T": 4, "A": 5}[t]

    def side(t, i, j):
        r = min(5, i+j) - int(t == "A" and (i,j) == (5,0))
        rp = min(5, i+j+1) - int(t == "T" and (i,j) == (4,0))
        return r, r == rp

    m, n = marked_size(left), marked_size(right)
    top = (m, 8-m, n, 8-n)
    rank = {}
    for u in product(*(range(v+1) for v in top)):
        l, lp = side(left, *u[:2])
        r, rp = side(right, *u[2:])
        rank[u] = l+r-int(lp and rp)
    flats = [u for u in rank if all(
        rank[u[:j]+(u[j]+1,)+u[j+1:]] > rank[u]
        for j in range(4) if u[j] < top[j])]
    flags = {}
    for u in sorted(flats, key=rank.get):
        r = rank[u]
        f = [1] + [0]*((1 << max(0, r-1))-1)
        for v, fv in flags.items():
            k = rank[v]
            if 0 < k < r and all(i <= j for i,j in zip(v,u)):
                mult = prod(comb(j,i) for i,j in zip(v,u))
                bit = 1 << (k-1)
                for mask, a in enumerate(fv):
                    f[bit | mask] += mult*a
        flags[u] = f
    assert rank[top] == 9
    beta = flags[top].copy()
    for j in range(8):
        for mask in range(256):
            if mask & (1 << j):
                beta[mask] -= beta[mask ^ (1 << j)]
    assert min(beta) >= 0
    g = [0]*5
    for s in range(128):
        if not s & (s << 1):
            g[s.bit_count()] += beta[255 ^ s]
    return tuple(g)

seeds = {(l,r): seed(l,r) for l,r in product("NTA", repeat=2)}
assert all(g == seeds[r,l] for (l,r),g in seeds.items())
for key, g in seeds.items():
    print("seed", "".join(key), g)
for l,r in ("TT", "TA", "AA"):
    print("mixed difference", l+r, tuple(a-b-c+d for a,b,c,d in
          zip(seeds[l,r], seeds[l,"N"], seeds["N",r], seeds["N","N"])))

def interpolate(i,j,k,l):
    w = dict(zip("NTA", (1-i-j,i,j)))
    v = dict(zip("NTA", (1-k-l,k,l)))
    return tuple(sum(w[a]*v[b]*g[h] for (a,b),g in seeds.items()) for h in range(5))

z = sp.Symbol("z")
def variations(vals):
    signs = [1 if v > 0 else -1 for v in vals if v != 0]
    return sum(a != b for a,b in zip(signs, signs[1:]))

@cache
def sturm(g):
    p = sp.Poly.from_list(g[::-1], z, domain=sp.ZZ)
    q = p.sqf_part().to_field()
    seq = q.sturm()
    return (q.degree(), variations([(-1)**s.degree()*s.LC() for s in seq]),
            variations([s.nth(0) for s in seq]))

hist, distinct, first_bad = Counter(), set(), None
for counts in product(range(9),range(7),range(9),range(7)):
    g = interpolate(*counts)
    assert min(g) > 0
    distinct.add(g)
    d, vm, v0 = sturm(g)
    hist[d,vm,v0] += 1
    if vm-v0 != d and first_bad is None:
        first_bad = counts
print("tuples, distinct quartics, (square-free degree,V(-inf),V(0)) histogram:",
      sum(hist.values()), len(distinct), dict(hist), flush=True)

cuts = sorted({Fraction(-a,b) for a in (1,2,3,4,8) for b in
               (1,2,3,4,5,6,8,10,12,16,24,32,48,64,96,128)})
bounds = {}
for t in cuts:
    weights = [t.numerator**h * t.denominator**(4-h) for h in range(5)]
    vals = [sum(a*b for a,b in zip(g,weights)) for g in distinct]
    bounds[t] = min(vals),max(vals)
triples = [(a,b,c) for a,b,c in combinations(cuts,3)
           if bounds[a][1]<0<bounds[b][0] and bounds[c][1]<0]
if triples:
    a,b,c = min(triples, key=lambda ts: sum(abs(t.numerator)+t.denominator for t in ts))
    print("common interior cuts:", str(a), str(b), str(c))
    print("signed minima (leading, three denominator-cleared evaluations, constant):",
          (min(g[4] for g in distinct), -bounds[a][1], bounds[b][0],
           -bounds[c][1], min(g[0] for g in distinct)))

# Independent reconstruction: take ranks by intersections with bases of the
# 2-sum, enumerate actual labeled flats, then use the augmented subflat recursion.
def direct(left, right):
    def maxima(forbidden):
        groups = [[], []]
        for q in five:
            if q not in forbidden:
                groups[int(0 in q)].append(sum(1 << (i-1) for i in q if i))
        return [np.array([max((s & b).bit_count() for b in group) for s in range(256)],
                         dtype=np.int16) for group in groups]
    l0,l1 = maxima(left)
    r0,r1 = maxima(right)
    rank = np.maximum(l0[:,None]+r1[None,:], l1[:,None]+r0[None,:]).ravel()
    ids = np.arange(65536)
    flat = np.ones(65536, dtype=bool)
    for j in range(16):
        bit = 1 << j
        flat &= ((ids & bit) != 0) | (rank[ids | bit] > rank)
    ix = [ids[flat & (rank == j)] for j in range(10)]
    assert ix[0].tolist() == [0] and ix[9].tolist() == [65535]
    F = [np.zeros((len(row), j+1), dtype=object) for j,row in enumerate(ix)]
    F[0][0,0] = 1
    H = np.zeros(10, dtype=object)
    for j in range(9):
        sums = np.zeros((65536,j+1), dtype=object)
        sums[ix[j]] = F[j]
        for b in range(16):
            v = sums.reshape(-1,2,1 << b,j+1)
            v[:,1] += v[:,0]
        H[9-j:] += (-1)**(9-j)*sums[-1]
        for k in range(j+1,10):
            d = k-j
            contribution = (-1)**(d+1)*sums[ix[k]]
            for shift in range(d+1):
                F[k][:, shift:shift+j+1] += contribution
    H += F[9][0]
    assert H[9] == 0
    return tuple(H[:9]), tuple(map(len,ix))

counts = first_bad if first_bad is not None else (8,6,8,6)
i,j,k,l = counts
left, right = T[:i]+A[:j], T[:k]+A[:l]
H, flat_counts = direct(set(left),set(right))
g = interpolate(*counts)
expected = tuple(sum(g[h]*comb(8-2*h, n-h) for h in range(5) if h <= n <= 8-h)
                 for n in range(9))
assert H == expected
print("direct check counts, flats by rank, gamma, H* ascending:", counts, flat_counts, g, H)
if first_bad is not None:
    print("CANDIDATE left:", left, "right:", right, "Sturm:", sturm(g))
else:
    print("No root deficit among all 2^28 ordered mask pairs.")
```
