```python
from functools import cache
from itertools import product, accumulate
from math import comb, gcd
from time import monotonic
import sympy as sp

# Extend in rank along the narrowest-gap profile, retaining the other
# three profiles as controls. Certify all n >= r at each rank tested.
z = sp.Symbol("z")
start = monotonic()

@cache
def gaussian(n, k):
    if not 0 <= k <= n:
        return 0
    if k == 0 or k == n:
        return 1
    return gaussian(n-1, k-1) + (gaussian(n-1, k) << k)

# In V/C the two distinguished subspaces are disjoint.
@cache
def qsubs(Q, k):
    w, a, b = Q
    if k == w:
        return ((Q, 1),)
    out = {}
    for p, q in product((0, 1), repeat=2):
        m = ((((1 << a)-1)**p * ((1 << b)-1)**q) << (w-a-b)) - (p == q == 0)
        if m:
            for P, v in qsubs((w-1, a-p, b-q), k):
                out[P] = out.get(P, 0) + m*v
    div = (1 << (w-k))-1
    assert all(v % div == 0 for v in out.values())
    return tuple((P, v//div) for P, v in out.items())

def spanned(i, P):
    k, a, b = P
    return i+k == 0 or (max(a,b) < k and not (a == b == k-1 and a > 0))

@cache
def aggregate(i, Q, k):
    row = [0]*(i+k+1)
    for P, m in qsubs(Q, k):
        if spanned(i, P):
            for h, v in enumerate(invrow(i, P)):
                row[h] += m*v
    return tuple(row)

@cache
def invrow(c, Q):
    w = c+Q[0]
    if w == 0:
        return (1,)
    diff = [0]*(w+2)
    for k in range(Q[0]+1):
        for i in range(c+1):
            d = w-k-i
            if d == 0:
                continue
            m = gaussian(c, i) << ((c-i)*k)
            if d % 2 == 0:
                m = -m
            for h, v in enumerate(aggregate(i, Q, k)):
                diff[h] += m*v
                diff[h+d+1] -= m*v
    row = tuple(accumulate(diff))
    assert row[-1] == 0 and row[:-1] == row[-2::-1]
    return row[:-1]

def gamma_basis(row):
    R = len(row)-1
    g = []
    for i in range(R//2+1):
        v = row[i]
        g.append(v)
        for h in range(R-2*i+1):
            row[i+h] -= v*comb(R-2*i,h)
    assert not any(row)
    return g

def primitive(v):
    d = gcd(*v)
    assert d
    return tuple(a//d for a in v)

def newton_rows(r, bcod, delta):
    R = r-1
    m = 2+bcod-delta
    Q = (m, m-2, m-bcod)
    samples = [[0]*(R//2+1) for _ in range(R+1)]
    for k in range(m+1):
        for i in range(R-k+1):
            d = r-i-k
            diff = [0]*(r+1)
            for h, v in enumerate(aggregate(i, Q, k)):
                diff[h] += v
                diff[h+d] -= v
            vals = list(accumulate(diff))
            assert vals.pop() == 0
            g = gamma_basis(vals)
            for a, sample in enumerate(samples):
                c = r+a-m
                if c >= i:
                    mult = gaussian(c,i) << ((c-i)*k)
                    if d % 2 == 0:
                        mult = -mult
                    for j, v in enumerate(g):
                        sample[j] += mult*v
    # Degree <= R in 2^(n-r), since for each (i,k) the counting
    # polynomial has degree i+k. These are positively scaled Newton
    # coefficients on nodes 1,2,4,..., not just individual evaluations.
    if r == 9 and bcod == 3 and delta == 0:
        assert samples[1] == [14415525755505,203241346259851,627499585317671,
                              424978906433820,30217794912945]
    rows = []
    for a in range(R+1):
        rows.append(primitive(samples[0]))
        samples = [[y-(x << a) for x,y in zip(lo,hi)]
                   for lo,hi in zip(samples,samples[1:])]
    return rows

@cache
def boxes(g):
    P = sp.Poly.from_list([v*(-1)**j for j,v in enumerate(g)][::-1], z, domain=sp.ZZ)
    intervals = P.intervals(eps=sp.Rational(1,10**11))
    if len(intervals) != len(g)-1 or any(m != 1 or a <= 0 for (a,b),m in intervals):
        return None
    return tuple(pair for pair, mult in intervals)

def dyadic(lo, hi):
    if lo >= hi:
        return None
    q = 1
    while True:
        p = int(lo*q)+1
        if p < hi*q:
            return (p,q)
        q *= 2

def signed_test(g, index, sep):
    p,q = sep
    v = g[-1]
    powq = 1
    for a in reversed(g[:-1]):
        powq *= q
        v = -p*v + powq*a
    return (-1)**index*v > 0

def separators(rows):
    h = len(rows[0])-1
    if any(g[0] <= 0 or g[-1] <= 0 for g in rows):
        return None
    selected = {rows[0], rows[-1]}
    while True:
        bb = [boxes(g) for g in selected]
        if any(b is None for b in bb):
            return None
        ss = [dyadic(max(b[j][1] for b in bb), min(b[j+1][0] for b in bb))
              for j in range(h-1)]
        if None in ss:
            return None
        bad = next((g for g in rows
                    if any(not signed_test(g,j,s) for j,s in enumerate(ss,1))), None)
        if bad is None:
            return ss
        assert bad not in selected
        selected.add(bad)

last = None
for r in range(9, 42):
    groups = {(b,d): newton_rows(r,b,d) for b,d in product((3,4),(0,1))}
    ss = separators([g for rows in groups.values() for g in rows])
    if ss is None:
        print("No joint separator certificate at r =", r,
              "individual certificates", {key:separators(rows) for key,rows in groups.items()},
              flush=True)
        break
    last = r
    if r in (9,11,15,21,31,41):
        pair_gaps = []
        for delta in (0,1):
            bb = boxes(groups[3,delta][0])
            k = min(range(len(bb)-1), key=lambda j:bb[j+1][0]-bb[j][1])
            pair_gaps.append((k+1, int(sp.floor((bb[k+1][0]-bb[k][1])*10**9)),
                              int(sp.ceiling((bb[k+1][1]-bb[k][0])*10**9))))
        print("r",r,"positive separator magnitudes",ss,
              "n=r cod(2,3) closest gaps (index from zero, bounds * 10^9), delta=0,1",
              pair_gaps,flush=True)
    if monotonic()-start > 225:
        break
print("joint certificates for every rank 9 through",last,
      "both codimension pairs, both intersections, all n>=r",flush=True)
```
