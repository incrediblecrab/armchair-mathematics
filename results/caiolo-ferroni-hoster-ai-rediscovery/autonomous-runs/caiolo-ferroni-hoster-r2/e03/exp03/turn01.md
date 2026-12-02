```python
from itertools import product
from math import comb, prod
from fractions import Fraction
import numpy as np
import sympy as sp

x = sp.Symbol("x")
edges = [(i, 3+j) for i in range(3) for j in range(3)]

def components(mask):
    parent = list(range(6))
    def root(i):
        while parent[i] != i:
            i = parent[i]
        return i
    for e, (u, v) in enumerate(edges):
        if mask >> e & 1:
            parent[root(u)] = root(v)
    return len({root(i) for i in range(6)})

cc = [components(s) for s in range(512)]
bridges = [sum(1 << e for e in range(9)
               if s >> e & 1 and cc[s ^ (1 << e)] > cc[s])
           for s in range(512)]

def sturm_certificate(h):
    p = sp.Poly.from_list(h[::-1], gens=x, domain=sp.QQ)
    s = p.sqf_part()
    chain = [s, s.diff()]
    while True:
        t = -chain[-2].rem(chain[-1])
        if t.is_zero:
            break
        # Rescale only by positive rationals to preserve Sturm signs.
        t = t.clear_denoms(convert=True)[1].primitive()[1]
        chain.append(t.set_domain(sp.QQ))
    def variations(values):
        signs = [1 if v > 0 else -1 for v in values if v != 0]
        return sum(a != b for a, b in zip(signs, signs[1:]))
    return (s.degree(),
            variations([t.LC() * (-1)**t.degree() for t in chain]),
            variations([t.nth(0) for t in chain]),
            variations([t.LC() for t in chain]))

def compute(lengths):
    m = sum(lengths)
    r = m - 5
    dims = tuple(n+1 for n in lengths)
    N = prod(dims)
    rank = np.full(N, -1, dtype=int)
    labelled_flats = 0
    for i, b in enumerate(product(*(range(n) for n in dims))):
        remaining = [n-k for n, k in zip(lengths, b)]
        support = sum(1 << e for e, k in enumerate(remaining) if k)
        singles = sum(1 << e for e, k in enumerate(remaining) if k == 1)
        if not (bridges[support] & singles):
            rank[i] = sum(b) + 1 - cc[support]
            labelled_flats += prod(comb(n,k) for n,k in zip(lengths,b))
    rows = [np.flatnonzero(rank == j) for j in range(r+1)]
    assert rows[0].tolist() == [0] and rows[r].tolist() == [N-1]

    F = np.zeros((N,r+1), dtype=object)
    F[0,0] = 1
    corr = np.zeros(r+1, dtype=object)
    corr_rev = corr.copy()
    for j in range(r):
        sums = np.zeros((N,j+1), dtype=object)
        sums[rows[j]] = F[rows[j],:j+1]
        grid = sums.reshape(dims+(j+1,))
        # At b, accumulate rank-j subflats a with multiplicity prod C(b_i,a_i).
        for axis, n in enumerate(lengths):
            v = np.moveaxis(grid, axis, 0)
            for k in range(n,0,-1):
                for a in range(k):
                    v[k] += comb(k,a)*v[a]
        for q in range(j+1,r+1):
            d = q-j
            contribution = (-1)**(d+1) * sums[rows[q]]
            out = F[rows[q],:q+1]
            for k in range(d+1):
                out[:,k:k+j+1] += contribution
            F[rows[q],:q+1] = out
        d = r-j
        corr[d:d+j+1] += (-1)**d * sums[-1]
        corr_rev[:j+1] += (-1)**d * sums[-1]

    hfull = (F[-1] + corr).tolist()
    assert hfull[-1] == 0
    h = list(map(int,hfull[:-1]))
    assert [0]+h == (F[-1]+corr_rev).tolist()
    assert h == h[::-1]
    # Independent constant-term check: a cographic spanning set is precisely
    # the complement of a forest, which takes at most one copy per bundle.
    mu_signed = sum((-1)**(r+m-s.bit_count()) *
                    prod(lengths[e] for e in range(9) if s >> e & 1)
                    for s in range(512) if s.bit_count() == 6-cc[s])
    assert h[0] == mu_signed > 0

    D = r-1
    residual = h.copy()
    gamma = []
    for j in range(D//2+1):
        g = residual[j]
        gamma.append(g)
        for k in range(D-2*j+1):
            residual[j+k] -= g*comb(D-2*j,k)
    assert not any(residual)
    return sum(map(len,rows)), labelled_flats, gamma, sturm_certificate(h), h

def common_separators(gs):
    d = len(gs[0])-1
    grid = sorted({-Fraction(k)*Fraction(2)**e
                   for k in (1,3,5) for e in range(-25,10)})
    sign = (-1)**d
    found = []
    for t in grid:
        vals = [sum(a*t.numerator**j*t.denominator**(d-j)
                    for j,a in enumerate(g)) for g in gs]
        if all((-sign)*v > 0 for v in vals):
            sign = -sign
            found.append((str(t), min(sign*v for v in vals)))
            if len(found) == d-1:
                return found
    return None

print("edge index = 3*i+j for L_i--R_j; Sturm tuple = (sqf degree,V(-inf),V(0),V(+inf))")
for triple in [(2,3,5),(3,4,5)]:
    cases = [("star",(0,1,2),triple), ("matching",(0,4,8),triple)]
    for mid in triple:
        a,c = [n for n in triple if n != mid]
        cases.append((f"path-middle-{mid}",(0,3,4),(a,mid,c)))
    gammas = []
    for name, pos, sizes in cases:
        lengths = [1]*9
        for e,n in zip(pos,sizes):
            lengths[e] = n
        types, total, g, cert, h = compute(lengths)
        gammas.append(g)
        print(triple, name, "flat types/labelled", (types,total),
              "gamma ascending", g, "Sturm", cert, flush=True)
        if cert[1]-cert[2] != cert[0]:
            print("CANDIDATE: row-major lengths", lengths, "H* ascending", h, flush=True)
    print(triple, "common gamma separators and minimum absolute cleared evaluations:",
          common_separators(gammas), flush=True)
```
