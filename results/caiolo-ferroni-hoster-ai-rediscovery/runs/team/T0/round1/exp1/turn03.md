```python
from math import comb, prod
from itertools import combinations
import sympy as sp

z = sp.symbols("z")

def binpol(z, j):
    return sp.prod(z-i for i in range(j)) / sp.factorial(j)

def gamma_matrix(r, collapsed):
    # Entry (i,j) multiplies binom(z,j) in gamma_i.
    d = r-1
    full = (1 << d)-1
    mat = [[0]*(d+1) for _ in range(3)]
    for s in range(1 << (d-1)):
        if s & (s << 1):
            continue
        target = full ^ s
        mask = target
        while True:
            ranks = [j for j in range(1,d+1) if mask & (1 << (j-1))]
            if collapsed and ranks and ranks[-1] == d:
                ranks.pop()  # a single coatom containing all z points
            w = prod(comb(j,i) for i,j in zip(ranks,ranks[1:]))
            mat[s.bit_count()][ranks[-1] if ranks else 0] += (
                (-1)**((target ^ mask).bit_count()) * w)
            if not mask:
                break
            mask = (mask-1) & target
    return mat

for r in (5,6):
    d = r-1
    M = gamma_matrix(r,False)
    assert not any(any(row) for row in gamma_matrix(r,True))
    coeff = [4*b-16*a-c for a,b,c in zip(*M)]
    P = sp.expand(sum(v*binpol(z,j) for j,v in enumerate(coeff)))
    W = sp.expand((z-d+1)*P.subs(z,z+1)-(z+1)*P)
    diffs = []
    rest = W
    while rest != 0:
        diffs.append(rest.subs(z,r))
        rest = sp.expand(rest.subs(z,z+1)-rest)
    assert sp.expand(W - sum(v*binpol(z-r,j) for j,v in enumerate(diffs))) == 0
    assert P.subs(z,r) == 56 and all(v > 0 for v in diffs)
    print("rank",r,"coefficients of S(U_r,z) in binom(z,j):",coeff)
    print("coefficients of W(z) in binom(z-r,j):",diffs)

def explicit_check(r,n,h,m,H):
    elems = range(n)
    subsets = [sum(1 << i for i in c) for c in combinations(elems,r)]
    B = (1 << h)-1
    blocks = [B] + [s for s in subsets if (s&B).bit_count() <= r-2
                    and sum(i for i in elems if s >> i & 1) % n == 0][:m]
    assert len(blocks) == m+1
    bases = [s for s in subsets if all(s&b != s for b in blocks)]
    rank = [max((s&b).bit_count() for b in bases) for s in range(1 << n)]
    flats = [s for s in range(1 << n) if all(rank[s | (1 << i)] > rank[s]
             for i in elems if not (s >> i & 1))]
    lower = {s:[v for v in flats if v < s and (v&s) == v] for s in flats}
    top = flats[-1]
    # Propositions 4.6 and 4.7, independently of profile flag counts.
    for x in range(r):
        geom = [sum(x**i for i in range(k+1)) for k in range(r+1)]
        F = {0:1}
        for s in flats[1:]:
            F[s] = -sum((-1)**(rank[s]-rank[v])*geom[rank[s]-rank[v]]*F[v]
                        for v in lower[s])
        hx = sum(F[v]*(-x)**(r-rank[v]) for v in flats)
        assert hx == sum(a*x**i for i,a in enumerate(H))
    print("verified prefix",(r,n,h,m),"bases",len(bases),"flats",len(flats),"H",H)

explicit_check(5,8,6,2,[28,533,1240,533,28])
explicit_check(6,9,7,5,[45,1850,8541,8541,1850,45])
```
