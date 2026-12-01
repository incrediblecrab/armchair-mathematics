```python
from collections import Counter
from itertools import combinations, product

def graphic_flats():
    edges = list(combinations(range(4), 2))
    flats = {}
    for S in range(64):
        comp = [{v} for v in range(4)]
        for i, (v, w) in enumerate(edges):
            if S >> i & 1:
                V = next(c for c in comp if v in c)
                W = next(c for c in comp if w in c)
                if V != W:
                    V.update(W)
                    comp.remove(W)
        closure = sum(1 << i for i,(v,w) in enumerate(edges)
                      if any(v in c and w in c for c in comp))
        if closure == S:
            flats[S] = 4 - len(comp)
    return flats

def line(n):
    return [(0,0)] + [(1 << i,1) for i in range(n)] + [(2**n-1,2)]

def check(a, b, expected):
    levels = [[] for _ in range(8)]
    typ = {}
    for (u,i),(v,j),(w,k) in product(line(a), line(b), graphic_flats().items()):
        F = u | (v << a) | (w << (a+b))
        levels[i+j+k].append(F)
        typ[F] = (i,j,w.bit_count())
    E, = levels[7]
    K = levels[4]
    blocks = levels[5] + levels[6]
    low = sum(levels[:4], [])
    rank = {F:r for r in range(4) for F in levels[r]}
    rank.update(dict.fromkeys(K+blocks, 4))
    rank[E] = 5
    mu, poly = {}, {}

    def build(F, below):
        r = rank[F]
        col = {F:1}
        for W in below:
            for U,m in mu[W].items():
                col[U] = col.get(U,0) - m
        mu[F] = col
        # Theorem 4.1, grouping chains by the penultimate flat.
        p = [(-1)**r * col[0]] + [0]*max(0,r-1)
        for W in below:
            d = r - rank[W]
            coeff = (-1)**d * col[W]
            for j in range(1,d):
                for i,c in enumerate(poly[W]):
                    p[i+j] += coeff*c
        poly[F] = tuple(p)

    for F in low + K + blocks:
        build(F, [W for W in low if rank[W] < rank[F] and W & F == W])

    def gamma(chosen):
        hyper = [Y for Y in K if not any(Y & H == Y for H in chosen)] + list(chosen)
        build(E, low + hyper)
        p = poly[E]
        A, B = p[0], p[1]-4*p[0]
        C = p[2]-6*A-2*B
        assert p == (A,4*A+B,6*A+2*B+C,4*A+B,A)
        return A,B,C

    g0 = gamma([])
    assert g0 == expected
    def atcut(g):
        A,B,C = g
        return A-2*B+4*C

    gains, covered, orbit = {}, {}, {}
    for H in blocks:
        single = gamma([H])
        delta = tuple(u-v for u,v in zip(single,g0))
        assert orbit.setdefault(typ[H],delta) == delta
        gains[H] = atcut(delta)
        covered[H] = {Y for Y in K if Y & H == Y}
    pos = [H for H in blocks if gains[H] > 0]
    best, winner, valid = 0, (), 0
    for m in range(len(pos)+1):
        for chosen in combinations(pos,m):
            if any(covered[H] & covered[J] for H,J in combinations(chosen,2)):
                continue
            valid += 1
            added = sum(gains[H] for H in chosen)
            if added > best:
                best, winner = added, chosen
    g = gamma(winner)
    assert atcut(g) == atcut(g0) + best
    print((a,b), "Mobius parent quartic", gamma_parent_quartic(g0),
          "single-block checks", len(blocks), "positive delta(-2) (type,gain):multiplicity",
          dict(Counter((typ[H],gains[H]) for H in pos)),
          "compatible subsets of positive blocks", valid,
          "exact integral max G(-2)", atcut(g),
          "attainer types", [typ[H] for H in winner], "attainer gamma", g)

def gamma_parent_quartic(g):
    A,B,C = g
    return (A,4*A+B,6*A+2*B+C,4*A+B,A)

for a,b,expected in [(3,4,(193,2200,1021)), (3,5,(244,2734,1252)), (4,5,(329,3598,1617))]:
    check(a,b,expected)
```
