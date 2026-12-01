```python
from itertools import product
from fractions import Fraction
from math import comb, prod
import numpy as np

def orbit(v):
    v = tuple(v)
    return [w[i:] + w[:i] for w in (v, v[::-1]) for i in range(len(v))]

def rank(p):
    n = len(p)
    parent = list(range(n))
    def root(i):
        while parent[i] != i:
            i = parent[i]
        return i
    for i, e in enumerate(p):
        if e:
            parent[root(i)] = root((i + 1) % n)
    vertices, edges = [0]*n, [0]*n
    for i, e in enumerate(p):
        vertices[root(i)] += 1
        edges[root(i)] += e
    return sum(map(min, vertices, edges))

def model(thick):
    # The last axis indexes squarefree monomials in y_i = k_i - 2
    # for the thick links. Entries count chains across all labelled flats.
    n = len(thick)
    shape = tuple(2 + t for t in thick)
    h = sum(thick)
    lanes = 1 << h
    ranks = {p: rank(p) for p in product(*(range(d) for d in shape))}
    flats = [[] for _ in range(n+1)]
    for p, r in ranks.items():
        if all(ranks[p[:i] + (s+1,) + p[i+1:]] > r
               for i, s in enumerate(p) if s+1 < shape[i]):
            flats[r].append(np.ravel_multi_index(p, shape))
    flats = [np.array(a, dtype=int) for a in flats]
    ids = np.arange(lanes)
    pairs = {}
    for i, t in enumerate(thick):
        if t:
            bit = 1 << sum(thick[:i])
            lo = ids[(ids & bit) == 0]
            pairs[i] = lo, lo + bit

    def upward(A):
        Z = A.copy().reshape(shape + (lanes,))
        for i, t in enumerate(thick):
            v = np.moveaxis(Z, i, 0)
            if t:
                # A full upper bundle has a unique extension from any
                # lower choice. A newly singled bundle has 2+y_i choices.
                v[2] += v[0] + v[1]
                v[1] += 2*v[0]
                lo, hi = pairs[i]
                v[1][..., hi] += v[0][..., lo]
            else:
                v[1] += v[0]
        return Z.reshape(-1, lanes)

    size = prod(shape)
    alpha = np.zeros((1 << (n-1), lanes), dtype=object)
    alpha[0, 0] = 1
    A = np.zeros((size, lanes), dtype=object)
    A[0, 0] = 1
    def visit(A, last, mask):
        Z = upward(A)
        for r in range(last+1, n):
            newmask = mask | (1 << (r-1))
            rows = flats[r]
            V = Z[rows]
            alpha[newmask] = V.sum(axis=0)
            if r < n-1:
                B = np.zeros_like(A)
                B[rows] = V
                visit(B, r, newmask)
    visit(A, 0, 0)
    beta = alpha.copy()
    for j in range(n-1):
        for m in range(1 << (n-1)):
            if m & (1 << j):
                beta[m] -= beta[m ^ (1 << j)]
    d = (n-1)//2
    gamma = np.zeros((lanes, d+1), dtype=object)
    for s in range(1 << (n-2)):
        if not (s & (s << 1)):
            gamma[:, s.bit_count()] += beta[(1 << (n-1))-1-s]
    return [tuple(map(int, row)) for row in gamma]

def value(row, s):
    # denominator^degree * Gamma(-s)
    a, b = s.numerator, s.denominator
    return sum(c*(-a)**i*b**(len(row)-1-i) for i,c in enumerate(row))

def ordinary(g):
    D = 2*(len(g)-1)
    return tuple(sum(c*comb(D-2*i,j-i) for i,c in enumerate(g)
                     if 0 <= j-i <= D-2*i) for j in range(D+1))

examples = {5: [(4,2,3,2,5)],
            7: [(5,5,1,2,1,2,1), (4,3,2,5,2,7,2), (6,1,6,1,6,1,6)]}
for n in (5,7):
    patterns = sorted({min(orbit(p)) for p in product(range(2),repeat=n) if any(p)})
    models = {p:model(p) for p in patterns}
    rows = [r for R in models.values() for r in R if any(r)]
    distinct = sorted(set(rows))
    bases = [R[0] for R in models.values()]
    d = (n-1)//2
    print("CYCLE", n, "thickness patterns",len(patterns),"monomials",sum(map(len,models.values())),
          "nonzero",len(rows),"distinct gamma rows",len(distinct),flush=True)
    print("coordinate minima (all nonzero rows; base rows)",
          [min(r[j] for r in rows) for j in range(d+1)],
          [min(r[j] for r in bases) for j in range(d+1)])
    rationals = sorted({Fraction(a,b) for a in range(1,65) for b in range(1,129)})
    for sign in ((-1,) if d==2 else (-1,1)):
        # For cubic, seek interior sign witnesses rather than the sign at infinity/zero.
        keep = [s for s in rationals if (s <= 1 if sign==-1 else s >= Fraction(1,8))
                and all(sign*value(r,s)>=0 for r in distinct)
                and all(sign*value(r,s)>0 for r in bases)]
        if keep:
            s = min(keep, key=lambda x:(x.numerator+x.denominator,x.denominator))
            print("sign",sign,"witness s",s,"signed scaled minima (nonzero; base)",
                  min(sign*value(r,s) for r in distinct),min(sign*value(r,s) for r in bases),
                  "sampled witness range",min(keep),max(keep))
        else:
            print("no common sampled witness for sign",sign)
    for sizes in examples[n]:
        p = min(orbit(tuple(int(k>1) for k in sizes)))
        ks = next(w for w in orbit(sizes) if tuple(int(k>1) for k in w)==p)
        y = [k-2 for k in ks if k>1]
        g = tuple(sum(row[j]*prod(v for i,v in enumerate(y) if m & (1<<i))
                      for m,row in enumerate(models[p])) for j in range(d+1))
        print("example",sizes,"gamma",g,"H ascending",ordinary(g))
    print(flush=True)
```
