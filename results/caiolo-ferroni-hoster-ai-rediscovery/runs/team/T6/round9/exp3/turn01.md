```python
from itertools import combinations
from math import comb
import numpy as np
import sympy as sp

lines = sorted({tuple(sorted((i, j, i ^ j))) for i, j in combinations(range(1, 8), 2)})
patterns = {
    "C": tuple(i for i, L in enumerate(lines) if 1 in L),
    "T": tuple(lines.index(L) for L in [(1, 2, 3), (1, 4, 5), (2, 4, 6)]),
}
supports = [sum(1 << (p-1) for p in L) for L in lines]
grid = np.indices((4,)*7, dtype=np.int16)
rank = np.full((4,)*7, 7, dtype=np.int16)
for U in range(128):
    cost = sum((grid[i] for i, L in enumerate(supports) if L & ~U), U.bit_count())
    np.minimum(rank, cost, out=rank)
for name, triple in patterns.items():
    def heavy_rank(indices):
        return int(rank[tuple(3 if i in indices else 0 for i in range(7))])
    assert [heavy_rank(pair) for pair in combinations(triple, 2)] == [5]*3
    assert heavy_rank(triple) == {"C": 7, "T": 6}[name]

def flat_ranks(caps):
    r = rank[tuple(slice(0, k+1) for k in caps)]
    flat = np.ones(r.shape, dtype=bool)
    for i in range(7):
        a, b = flat.swapaxes(0, i), r.swapaxes(0, i)
        a[:-1] &= b[:-1] < b[1:]
    return np.where(flat, r, -1)

def contained(A, sizes):
    # For each fixed upper representative, sum over all lower representatives.
    A = A.copy()
    for i, s in enumerate(sizes):
        w = A.swapaxes(0, i)
        if s >= 3:
            w[3] += comb(s, 2)*w[2] + s*w[1] + w[0]
        if s >= 2:
            w[2] += 2*w[1] + w[0]
        w[1] += w[0]
    return A

def gamma(sizes, fr):
    # Uninverted flag counts never exceed the number of ordered selections
    # of at most six elements: a flag can be encoded by a rank-adapted basis.
    assert 64 * sum(sizes)**6 < 2**63
    masks = [fr == k for k in range(7)]
    alpha = [0]*64
    def visit(mask, last, counts):
        alpha[mask] = int(counts[(-1,)*7])
        for k in range(last+1, 7):
            visit(mask | (1 << (k-1)), k, contained(counts*masks[k], sizes))
    visit(0, 0, np.ones(fr.shape, dtype=np.int64))
    assert alpha[1] == sum(sizes) and alpha[2] == comb(sum(sizes), 2)
    beta = alpha.copy()
    for i in range(6):
        for mask in range(64):
            if mask & (1 << i):
                beta[mask] -= beta[mask ^ (1 << i)]
    assert min(beta) >= 0
    g = [0]*4
    for S in range(32):
        if not (S & (S << 1)):
            g[S.bit_count()] += beta[63 ^ S]
    # Independent constant-term check: signed sum over all spanning subsets.
    signed = np.ones(fr.shape, dtype=np.int64)
    for i, s in enumerate(sizes):
        w = [(-1)**k*comb(s,k) for k in range(min(s,2)+1)]
        if s >= 3:
            w.append(-sum(w))
        shape = [1]*7
        shape[i] = len(w)
        signed *= np.array(w, dtype=np.int64).reshape(shape)
    r = rank[tuple(slice(0, d) for d in fr.shape)]
    assert g[0] == -int(signed[r == 7].sum())
    return tuple(g)

u = sp.symbols("u")  # m = 3 + u
one = sp.Poly(1, u, domain=sp.QQ)
def reconstruct(values):
    b, p = one, 0*one
    v = list(values)
    for k in range(7):
        p += b*v[0]
        v = [y-x for x,y in zip(v,v[1:])]
        b = (b * sp.Poly(u-k,u,domain=sp.QQ)).mul_ground(sp.Rational(1,k+1))
    assert v == [0] and all(p.eval(i) == z for i,z in enumerate(values))
    return p

families = {}
for n in (1, 2, 3, 6):
    for name, triple in patterns.items():
        def sizes(m):
            return tuple(m if i in triple else n for i in range(7))
        fr = flat_ranks(tuple(min(s,3) for s in sizes(3)))
        vals = [gamma(sizes(m), fr) for m in range(3,11)]
        P = tuple(reconstruct(col) for col in zip(*vals))
        a,b,c,d = P
        D = b*b*c*c - 4*a*c**3 - 4*b**3*d - 27*a*a*d*d + 18*a*b*c*d
        intervals = D.intervals(eps=sp.Rational(1,64))
        relevant = [(l,h,k) for ((l,h),k) in intervals if h >= 0]
        families[n,name] = P
        print(n, name, "flat types by rank", [int((fr==j).sum()) for j in range(8)],
              "Gamma(m=3,9)", vals[0], vals[6], flush=True)
        print("degrees", [p.degree() for p in P], D.degree(),
              "min shifted coeffs of a,b,c,d,D", [min(p.all_coeffs()) for p in (*P,D)],
              "D(3)", D.eval(0), "# distinct real D-roots", len(intervals),
              "isolators meeting u>=0", relevant, flush=True)
        print("Newton rows (one row per Gamma coefficient)",
              [list(map(int,[sum((-1)**(k-j)*comb(k,j)*v[j] for j in range(k+1))
                             for k in range(7)])) for v in zip(*vals)], flush=True)
    diff = [p-q for p,q in zip(families[n,"C"], families[n,"T"])]
    print("C minus T, factored (u=m-3)", [sp.factor(z.as_expr()) for z in diff], flush=True)

for tau in [-1, -sp.Rational(1,2), -sp.Rational(1,4), -sp.Rational(1,8),
            -sp.Rational(1,10), -sp.Rational(1,16)]:
    pp = [sum((p*tau**j for j,p in enumerate(P)), 0*one) for P in families.values()]
    coeffs = [z for p in pp for z in p.all_coeffs()]
    print("common separator check", tau, "shifted coefficient range", min(coeffs), max(coeffs))
```
