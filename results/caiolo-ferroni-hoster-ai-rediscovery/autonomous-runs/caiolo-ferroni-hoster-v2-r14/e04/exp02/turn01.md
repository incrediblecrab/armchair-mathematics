```python
from itertools import product
from functools import cache
from math import comb, prod
from fractions import Fraction
import sympy as sp

N = [(1, 2), (3, 4), (5, 6), (2, 3, 7), (4, 5, 7), (6, 1, 7)]
cap = tuple(map(len, N))
masks = [sum(1 << (s-1) for s in ns) for ns in N]
covers = [(s.bit_count(), [i for i, m in enumerate(masks) if m & ~s])
          for s in range(128)]

@cache
def rank(a):
    owner = [None] * 8
    def augment(i, seen):
        for s in N[i]:
            if s not in seen:
                seen.add(s)
                if owner[s] is None or augment(owner[s], seen):
                    owner[s] = i
                    return True
        return False
    r = sum(augment(i, set()) for i, k in enumerate(a) for _ in range(k))
    assert r == min(k + sum(a[i] for i in outside) for k, outside in covers)
    return r

# A capped coordinate denotes the whole type in a flat. For a rank
# query the cap is exact, since a matching uses at most cap[i] copies.
flats = []
for a in product(*(range(k+1) for k in cap)):
    if all(rank(a[:i] + (k+1,) + a[i+1:]) > rank(a)
           for i, k in enumerate(a) if k < cap[i]):
        flats.append(a)
flats.sort(key=lambda a: (rank(a), a))
idx = {a: i for i, a in enumerate(flats)}
ranks = list(map(rank, flats))
assert ranks.count(0) == ranks.count(7) == 1 and flats[-1] == cap
subs = [[idx[a] for a in product(*(range(k+1) for k in b))
         if a in idx and a != b] for b in flats]
print("flat orbits by rank:", [ranks.count(i) for i in range(8)])

@cache
def compute(n):
    w = [[[comb(n[i] if b == k else b, n[i] if a == k else a)
           for a in range(b+1)] for b in range(k+1)] for i, k in enumerate(cap)]
    edges = [[(j, prod(w[i][b[i]][a] for i, a in enumerate(flats[j])))
              for j in js] for b, js in zip(flats, subs)]
    flags = []
    for r, es in zip(ranks, edges):
        f = [1] + [0] * ((1 << max(0, r-1)) - 1)
        for j, mult in es:
            if ranks[j]:
                bit = 1 << (ranks[j]-1)
                for s, val in enumerate(flags[j]):
                    f[bit | s] += mult * val
        flags.append(f)
    beta = flags[-1][:]
    for i in range(6):
        bit = 1 << i
        for s in range(64):
            if s & bit:
                beta[s] -= beta[s ^ bit]
    g = [0]*4
    for s in range(32):
        if not (s & (s << 1)):
            g[s.bit_count()] += beta[63 ^ s]

    # Independent kernel inversion at seven arguments, determining H of degree <=6.
    # Z_c[b,a] counts a-subflats of fixed b, weighted by c^(rank(b)-rank(a)).
    # With upper endpoint as row, the signed reversed kernel is Z_{-1} Z_{-t}^{-1}.
    # Solve (tI - Z_{-1} Z_{-t}^{-1})h=(t-1)e_bottom, with h=Z_{-t}y.
    for t in (0, 2, 3, 4, -1, -2, -3):
        y = []
        powers = [(-t)**d for d in range(8)]
        for i, es in enumerate(edges):
            p = q = 0
            for j, mult in es:
                d = ranks[i]-ranks[j]
                wy = mult*y[j]
                p += powers[d]*wy
                q += (-1 if d % 2 else 1)*wy
            yi, rem = divmod(q-t*p, t-1)
            assert rem == 0
            y.append(yi + int(i == 0))
        assert y[-1]+p == sum(g[j]*t**j*(1+t)**(6-2*j) for j in range(4))
    return tuple(g)

def population(place, u, v):
    return (u,3,3,v,4,4) if place == "overlap" else (u,3,3,4,v,4)

def disc(g):
    a,b,c,d = g
    return b*b*c*c - 4*a*c**3 - 4*b**3*d - 27*a*a*d*d + 18*a*b*c*d

U,V = sp.symbols("U V")
z,x = sp.symbols("z x")
all_newton = {}
for place in ("overlap", "disjoint"):
    samples = {(i,j): compute(population(place,3+i,4+j))
               for i in range(2) for j in range(3)}
    # Forward differences in basis binom(u-3,i) binom(v-4,j).
    coeff = {(i,j): tuple(sum((-1)**(i+j-k-l)*comb(i,k)*comb(j,l)*samples[k,l][h]
                               for k in range(i+1) for l in range(j+1))
                          for h in range(4))
             for i in range(2) for j in range(3)}
    all_newton[place] = coeff
    print("\n", place, "Newton vectors:", coeff, flush=True)

    def evaluate(u,v):
        b = (1, v-4, comb(v-4,2))
        return tuple(sum(b[j]*(coeff[0,j][h]+(u-3)*coeff[1,j][h]) for j in range(3))
                     for h in range(4))
    assert evaluate(8,11) == compute(population(place,8,11))

    basis = (1, V, V*(V-1)/2)
    gp = [sp.Poly(sum(basis[j]*(coeff[0,j][h]+U*coeff[1,j][h]) for j in range(3)),
                  U,V,domain=sp.QQ) for h in range(4)]
    dp = disc(gp)
    dc = [dp.nth(i,j) for i in range(5) for j in range(9)]
    assert dp.degree(U) <= 4 and dp.degree(V) <= 8
    print("shifted discriminant: bidegree", dp.degree_list(),
          "positive/zero/negative", tuple(sum(1 for c in dc if sp.sign(c)==s) for s in (1,0,-1)),
          "min coeff", min(dc), "constant", dc[0])
    print("shifted gamma power-basis minima:",
          [min(p.nth(i,j) for i in range(2) for j in range(3)) for p in gp])

    # Seek a shorter certificate: two common rational separators for all six Newton vectors.
    def signed_values(t):
        p,q = t.numerator,t.denominator
        return [a*q**3-b*p*q*q+c*p*p*q-d*p**3 for a,b,c,d in coeff.values()]
    ts = sorted({Fraction(p,q) for p in (1,2,3,4,5,7) for q in (1,2,3,4,6,8,12,16,32,64,128)})
    neg = [t for t in ts if max(signed_values(t)) < 0]
    pos = [t for t in ts if min(signed_values(t)) > 0]
    pairs = [(s,t) for s in neg for t in pos if s<t]
    if pairs:
        s,t = min(pairs,key=lambda st:(abs(st[0]-Fraction(1,8))+abs(st[1]-1),
                                        st[0].denominator+st[1].denominator))
        print("common separators -s,-t:", -s,-t,
              "min signed Newton coefficients for A,-den(s)^3 G(-s),den(t)^3 G(-t),D:",
              (min(g[0] for g in coeff.values()), -max(signed_values(s)),
               min(signed_values(t)), min(g[3] for g in coeff.values())))

    hits = []
    for label,us,vs in [
        ("grid",range(3,257),range(4,257)),
        ("dyadic",[2**k for k in (2,3,4,8,16,32,64,128,256)],
                  [2**k for k in (2,3,4,8,16,32,64,128,256)])]:
        low = None
        nonpositive = 0
        for u,v in product(us,vs):
            g = evaluate(u,v)
            d = disc(g)
            if low is None or d < low[0]:
                low = (d,u,v)
            if d <= 0:
                nonpositive += 1
                if d < 0 and not hits:
                    hits.append((u,v))
        print(label, "pairs",len(us)*len(vs),"nonpositive discriminants",nonpositive,
              "minimum (disc,u,v)",low)
    if hits:
        u,v = hits[0]
        g = compute(population(place,u,v))
        assert g == evaluate(u,v) and disc(g)<0
        H = sp.Poly(sum(g[j]*x**j*(1+x)**(6-2*j) for j in range(4)),x)
        sf = H.sqf_part()
        print("CANDIDATE",place,u,v,"gamma",g,"disc",disc(g),"H",H.as_expr(),
              "squarefree degree and real-root count",sf.degree(),sf.count_roots(-sp.oo,sp.oo))

print("overlap minus disjoint, nonzero Newton vectors:",
      {ij: tuple(a-b for a,b in zip(g,all_newton["disjoint"][ij]))
       for ij,g in all_newton["overlap"].items() if g != all_newton["disjoint"][ij]})
```
