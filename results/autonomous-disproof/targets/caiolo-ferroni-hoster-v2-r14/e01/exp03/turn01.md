```python
from collections import Counter
from itertools import combinations
from math import comb, factorial
import sympy as sp

t = sp.Symbol("t")

def vamos():
    pairs = [3 << (2*i) for i in range(4)]
    excluded = {a | b for a, b in combinations(pairs, 2)} - {pairs[2] | pairs[3]}
    bases = [b for b in range(256) if b.bit_count() == 4 and b not in excluded]
    rank = [max((s & b).bit_count() for b in bases) for s in range(256)]
    flats = [s for s in range(256) if all(rank[s | (1 << j)] > rank[s]
             for j in range(8) if not (s >> j) & 1)]
    typ = lambda s: (rank[s], s.bit_count())
    types = sorted(set(map(typ, flats)))
    rows = []
    for T in types:
        profiles = set()
        for f in flats:
            if typ(f) == T:
                c = Counter(typ(e) for e in flats if (e & f) == e)
                profiles.add(tuple(c[u] for u in types))
        assert len(profiles) == 1
        rows.append(profiles.pop())
    print("Vamos bases, flat types, downward rows:", len(bases), types, rows, flush=True)
    return [r for r, size in types], rows

def line(n):
    return [0, 1, 2], [(1, 0, 0), (1, 1, 0), (1, n, 1)]

def gamma(d, q, factor):
    ranks, B = factor
    G = [[1]]
    for i in range(1, d+1):
        p = G[-1]
        G.append([1] + [p[a-1] + q**a*p[a] for a in range(1, i)] + [1])
    flags = {}
    for i in range(d+1):
        for f, rf in enumerate(ranks):
            r = i + rf
            v = [0] * (1 << max(0, r-1))
            v[0] = 1
            for a in range(i+1):
                for e, count in enumerate(B[f]):
                    s = a + ranks[e]
                    if not count or not 0 < s < r:
                        continue
                    offset = 1 << (s-1)
                    mult = G[i][a] * count
                    for mask, value in enumerate(flags[a, e]):
                        v[offset + mask] += mult * value
            flags[i, f] = v
    h = flags[d, len(ranks)-1][:]
    r = d + ranks[-1]
    full = len(h)-1
    for j in range(r-1):
        bit = 1 << j
        for start in range(bit, len(h), 2*bit):
            for m in range(start, start+bit):
                h[m] -= h[m-bit]
    g = [0] * ((r-1)//2+1)
    for S in range(1 << (r-2)):
        if not (S & (S << 1)):
            g[S.bit_count()] += h[full ^ S]
    return g

# Input values at 0,1,...; return ordinary power coefficients, ascending.
def interpolate(vals):
    dif = list(map(int, vals))
    newton = []
    for k in range(len(vals)):
        c, rem = divmod(dif[0], factorial(k))
        assert rem == 0
        newton.append(c)
        dif = [b-a for a, b in zip(dif, dif[1:])]
    while len(newton) > 1 and not newton[-1]:
        newton.pop()
    p = [newton[-1]]
    for k in range(len(newton)-2, -1, -1):
        p = ([newton[k]-k*p[0]] +
             [p[j-1]-k*p[j] for j in range(1, len(p))] + [p[-1]])
    return p

def value(p, x):
    s = 0
    for c in reversed(p):
        s = s*x + c
    return s

V = vamos()
# Along a flag the product of Gaussian binomials has degree at most binom(d,2).
# The line component can choose a point at most once, so every flag count is affine in n.
def reconstruct(d, factor):
    samples = [gamma(d, q, factor) for q in range(2, 3+comb(d, 2))]
    return [interpolate(col) for col in zip(*samples)]

A = reconstruct(7, line(2))
A3 = reconstruct(7, line(3))
def coeff(p, k):
    return p[k] if k < len(p) else 0
B = [[coeff(p,j)-coeff(a,j) for j in range(max(len(p),len(a)))]
     for p, a in zip(A3,A)]
C = reconstruct(9, V)

def L(q, n):
    return [value(a,q-2) + (n-2)*value(b,q-2) for a,b in zip(A,B)]

def W(q):
    return [value(c,q-2) for c in C]

assert L(41,37) == gamma(7,41,line(37))
assert W(41) == gamma(9,41,V)
assert L(41,37)[0] == 36*41**21 and W(41)[0] == 30*41**36

def poly(g):
    return sp.Poly.from_list(g[::-1], t, domain=sp.ZZ)

def variations(v):
    signs = [1 if a > 0 else -1 for a in v if a]
    return sum(a != b for a,b in zip(signs,signs[1:]))

def sturm(g):
    p = poly(g)
    f = p.exquo(p.gcd(p.diff())).to_field()
    seq = f.sturm()
    left = variations([(-1)**h.degree()*h.LC() for h in seq])
    right = variations([h.TC() for h in seq])
    return f.degree(), left, right, left-right

for name,g in [("line(2,2)",L(2,2)),("line(2,3)",L(2,3)),("Vamos(2)",W(2))]:
    print(name, "gamma ascending:",g,"Sturm (sqf degree,V(-inf),V(0),count):",sturm(g))
print("Degrees and leading q-coefficients at n=2 and for Vamos:",
      [[(len(p)-1,p[-1]) for p in family] for family in (A,C)])
print("Gamma coefficient arrays in q-2,n-2 nonnegative:",
      all(k >= 0 for family in (A,B,C) for p in family for k in p), flush=True)

for name, cases in [
    ("line", [(q,n,L(q,n)) for q in [2,3,4,8,32,256,2**20]
              for n in [2,3,8,q+1,q*q,2**32]]),
    ("Vamos", [(q,None,W(q)) for q in [2,3,4,5,7,8,9,16,32,256,2**20]])]:
    counts = Counter()
    for q,n,g in cases:
        result = sturm(g)
        counts[result] += 1
        if result[-1] != result[0]:
            print("CANDIDATE:", name,q,n,g,result, flush=True)
    print(name, "sample Sturm profiles:", dict(counts), flush=True)

# Try to certify the entire parameter regions, not just sampled integers.
# Discriminant of a degree-m polynomial is homogeneous of degree 2m-2
# in its coefficients. These bounds therefore suffice for exact interpolation.
def disc(g):
    return int(poly(g).discriminant())

def summarize(name, rows):
    entries = [(i,j,c) for i,row in enumerate(rows) for j,c in enumerate(row)]
    neg = [(i,j) for i,j,c in entries if c < 0]
    pos = [c for i,j,c in entries if c > 0]
    print(name, "degrees (q-2,n-2):",
          (max(i for i,j,c in entries if c),max(j for i,j,c in entries if c)),
          "positive/negative counts:",(len(pos),len(neg)),
          "constant:",rows[0][0],"smallest positive:",min(pos),
          "first negative indices:",neg[:12],flush=True)

cols = [interpolate([disc(L(2+u,2+v)) for u in range(6*21+1)])
        for v in range(7)]
DL = [interpolate([coeff(p,i) for p in cols]) for i in range(max(map(len,cols)))]
assert sum(value(row,11)*5**i for i,row in enumerate(DL)) == disc(L(7,13))
summarize("quartic discriminant",DL)

DW = interpolate([disc(W(2+u)) for u in range(10*36+1)])
assert value(DW,367) == disc(W(369))
summarize("sextic discriminant",[[c] for c in DW])
```
