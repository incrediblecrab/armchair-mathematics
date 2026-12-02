```python
from functools import cache
from itertools import combinations, permutations, product
from math import comb
import numpy as np
import sympy as sp

# Index points by 0,...,6 in code, representing binary vectors 1,...,7.
P = tuple(range(7))
L = tuple(s for s in combinations(P, 3) if (s[0]+1) ^ (s[1]+1) == s[2]+1)
assert len(L) == 7
actions = []
for p in permutations(P):
    images = [tuple(sorted(p[i] for i in s)) for s in L]
    if all(s in L for s in images):
        actions.append(tuple(L.index(s) for s in images))
assert len(actions) == 168
def image(m, a):
    return sum(1 << a[j] for j in P if m >> j & 1)
reps = sorted({min(image(m, a) for a in actions) for m in range(128)})
print("lines (vector labels)", [tuple(i+1 for i in s) for s in L],
      "rank-9 masks up to symmetry", reps, flush=True)

# Raw size basis: product_i binom(n_i,h_i). A cyclic-core transition
# uses only sizes outside the smaller core, so no binomial linearization
# is needed. Only x^0,...,x^5 are needed for the rank-12 gamma vector.
def add_interval(out, f, d, multiplicity, augmented):
    # Propositions 4.6 and 4.7: [d+1]_x for F, [d]_x for H.
    a = multiplicity * (1 if d % 2 else -1)
    for i, v in enumerate(f):
        for j in range(min(d + int(augmented), 6-i)):
            out[i+j] += a*v

@cache
def aug(r, k, h):
    # [prod binom(n_i,h_i)] F^*(L(M|core) x Boolean(k)).
    # r=0,5,9,10; h contains only the coordinates on this core.
    if r+k == 0:
        return (1,0,0,0,0,0)
    out = [0]*6
    for b in range(k):
        add_interval(out, aug(r,b,h), k-b, comb(k,b), True)
    if r:
        l = sum(h)
        if l < r and max(h) < 5:
            for b in range(k+1):
                add_interval(out, aug(0,l+b,()), r+k-l-b, comb(k,b), True)
        if r in (9,10):
            for i, hi in enumerate(h):
                l = sum(h)-hi
                if l < r-5:
                    for b in range(k+1):
                        add_interval(out, aug(5,l+b,(hi,)), r+k-5-l-b,
                                     comb(k,b), True)
    return tuple(out)

@cache
def contribution(r,k,h):
    d = 12-r-k
    assert d > 0
    out = [0]*6
    add_interval(out, aug(r,k,h), d, 1, False)
    g = []
    for j in range(6):
        g.append(out[j]-sum(g[i]*comb(11-2*i,j-i) for i in range(j)))
    return tuple(g)

shape = (5,)*7
grid = np.indices(shape, dtype=np.int16).reshape(7,-1)
active = np.flatnonzero(grid.sum(axis=0) <= 11)
h = grid[:,active]
total = h.sum(axis=0)
ls = [h[list(s)].sum(axis=0) for s in L]
inc = [[j for j,s in enumerate(L) if i in s] for i in P]

def lookup(r, k, coords):
    # The finite table is computed with unbounded Python integers.
    n = 12-r
    ar = np.zeros((n,)+(5,)*len(coords)+(6,), dtype=np.int64)
    for b in range(n):
        for local in product(range(5), repeat=len(coords)):
            v = contribution(r,b,local)
            assert max(map(abs,v))*16 < 2**63
            ar[(b,)+local] = v
    return ar[(np.minimum(k,n-1),)+tuple(h[i] for i in coords)]

empty = lookup(0,total,())
points = [lookup(5,total-h[i],(i,)) for i in P]
lines = {(j,r): lookup(r,total-ls[j],L[j]) for j in P for r in (9,10)}

def raw_gamma(m):
    ranks = [9 if m>>j & 1 else 10 for j in P]
    ok = np.logical_and.reduce([ls[j] < ranks[j] for j in P])
    raw = empty*ok[:,None]
    for i in P:
        ok = total-h[i] < 7
        for j in inc[i]:
            ok &= ls[j]-h[i] < ranks[j]-5
        raw += points[i]*ok[:,None]
    for j,r in enumerate(ranks):
        raw += lines[j,r]*((total-ls[j]) < 12-r)[:,None]
    return raw

def shift_sizes(raw):
    # Vandermonde translates n_i=6+A_i into the binom(A_i,v_i) basis.
    ar = np.zeros((5**7,6), dtype=np.int64)
    ar[active] = raw
    ar = ar.reshape(shape+(6,))
    for i in P:
        bound = max(abs(int(ar.min())),abs(int(ar.max())))
        if ar.dtype != object and 57*bound >= 2**63:
            ar = ar.astype(object)
        prev = np.moveaxis(ar,i,0)
        nxt = prev.copy()
        for d in range(1,5):
            nxt[:-d] += comb(6,d)*prev[d:]
        ar = np.moveaxis(nxt,0,i)
    return ar.reshape(-1,6)[active]

# If all nonzero shifted coefficients pass the same alternating cuts,
# this certifies all seven independently variable sizes, not just rays.
cuts = [(1,512),(1,32),(3,16),(1,1)]
weights = np.array([[(-1)**j*(-a)**i*q**(5-i) for j,(a,q)
                     in enumerate(cuts,1)] for i in range(6)], dtype=object)
def evaluate(raw,sizes):
    out = [0]*6
    vals = [[comb(n,i) for i in range(5)] for n in sizes]
    for col,row in enumerate(raw):
        w = 1
        for i in P:
            w *= vals[i][int(h[i,col])]
        for j in range(6):
            out[j] += w*int(row[j])
    return tuple(out)

anchor_mask = reps[len(reps)//2]
for m in reps:
    raw = raw_gamma(m)
    shifted = shift_sizes(raw)
    nz = np.any(shifted != 0,axis=1)
    selected = shifted[nz].astype(object)
    signed = selected @ weights
    ends = selected[:,[0,5]]
    print("mask",m,"nonzero Newton rows",len(selected),
          "negative counts at four signed cuts", (signed<0).sum(axis=0).tolist(),
          "negative endpoint counts",(ends<0).sum(axis=0).tolist(),
          "constant row strictly passes", bool((signed[0]>0).all() and (ends[0]>0).all()),
          flush=True)
    if (signed<0).any():
        i,j = np.argwhere(signed<0)[0]
        print("first failed cut (not a counterexample)", j,
              "multi-index",h[:,np.flatnonzero(nz)[i]].tolist(),
              "coefficient gamma",selected[i].tolist(), flush=True)
    if m == anchor_mask:
        x = sp.symbols("x")
        for sizes in [(6,)*7, (11,11,11,6,6,6,6), (11,11,6,11,6,6,6),
                      (11,11,11,19,6,6,6)]:
            g = evaluate(raw,sizes)
            H = sp.Poly(sum(c*x**i*(1+x)**(11-2*i) for i,c in enumerate(g)),x)
            sq = H.sqf_part()
            st = sq.sturm()
            def variations(s):
                s = [v for v in s if v]
                return sum(a!=b for a,b in zip(s,s[1:]))
            v = [variations([sp.sign(p.LC())*(-1)**p.degree() for p in st]),
                 variations([sp.sign(p.eval(0)) for p in st]),
                 variations([sp.sign(p.LC()) for p in st])]
            print("anchor mask",m,"sizes",sizes,"gamma",g,
                  "squarefree degree",sq.degree(),"Sturm(-inf,0,+inf)",v, flush=True)
```
