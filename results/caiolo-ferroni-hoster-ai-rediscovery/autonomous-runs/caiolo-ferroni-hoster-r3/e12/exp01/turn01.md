```python
from itertools import product, combinations
from functools import lru_cache
from collections import Counter
from math import comb, prod
import sympy as sp

J = (1, 2, 4, 3, 6, 5)  # A, B, C, AB, BC, CA
cap = tuple(sum(c for b, c in zip((1, 2, 4), (2, 3, 4)) if s & b)
            for s in range(8))

def sub(r, s):
    return (r & s) == r

# A flat has a unique largest minimizing cut R (minimizers are union-closed).
# All classes inside R are full. Since the singleton classes fill their blocks,
# a cut missing part of R cannot improve on its union with R. Thus it suffices
# to require that every strict superset of R has strictly larger cut value.
patterns = {}
for S in range(8):
    for R in range(8):
        if not sub(R, S):
            continue
        js = tuple(j for j in J if sub(j, S) and not sub(j, R))
        tests = [(tuple(i for i, j in enumerate(js) if sub(j, U)),
                  cap[U] - cap[R])
                 for U in range(8) if R != U and sub(R, U) and sub(U, S)]
        ks = [k for k in product(*(range(cap[R | j] - cap[R]) for j in js))
              if all(sum(k[i] for i in inds) < lim for inds, lim in tests)]
        patterns[S, R] = js, ks

@lru_cache(None)
def flat_counts(S, R, ns):
    js, ks = patterns[S, R]
    choose = [[comb(n, k) for k in range(cap[R | j] - cap[R])]
              for j, n in zip(js, ns)]
    out = Counter()
    for k in ks:
        w = prod(row[v] for row, v in zip(choose, k))
        if w:
            out[sum(k)] += w
    return tuple(out.items())

def gamma(n):
    n = dict(zip(J, n))
    flats = [{} for _ in range(8)]
    for (S, R), (js, _) in patterns.items():
        for i, w in flat_counts(S, R, tuple(n[j] for j in js)):
            flats[S][R, i] = w

    def rank(a):
        return cap[a[0]] + a[1]

    # h[a] sums H*_{F,top} over all actual flats F of type a.
    # A type (S,i) restricts to the full S-matroid plus i coloops:
    # its rank is cap[S]+i and the inside elements already have rank cap[S].
    # Therefore lower-flat counts in a fixed upper flat are known, even
    # without assuming the upper intervals are isomorphic for a fixed type.
    h = {}
    for a, w in flats[7].items():
        d = 9 - rank(a)
        h[a] = [0]*d + [(-1)**d * w]  # T_d
    for b in sorted(h, key=rank, reverse=True):
        S, i = b
        hb = h[b]
        if rank(b) < 9:
            assert hb[-1] == 0 and hb[:-1] == hb[-2::-1]
        lower = Counter()
        for (R, j), w in flats[S].items():
            for p in range(i + 1):
                lower[R, j+p] += w * comb(i, p)
        assert lower.pop(b) == 1
        images = {}
        for a, w in lower.items():
            d = rank(b) - rank(a)
            assert d > 0 and a in h
            if d not in images:
                # Subtract K_d h[b] in KH*=T, K_d=(-1)^d(1+...+x^d).
                images[d] = [(-1)**(d+1) * sum(hb[max(0, k-d):k+1])
                             for k in range(len(hb)+d)]
            ha = h[a]
            for k, v in enumerate(images[d]):
                ha[k] += w*v
    rem = h[0, 0][:-1]
    g = []
    for i in range(5):
        g.append(rem[i])
        for k in range(9-2*i):
            rem[i+k] -= g[i]*comb(8-2*i, k)
    assert not any(rem)
    return tuple(g)

u, z = sp.symbols("u z")  # u=t-3
def sturm_data(p):
    q = p.sqf_part()
    chain = q.sturm()
    signs = (
        [sp.sign(f.LC()) * (-1)**f.degree() for f in chain],
        [sp.sign(f.eval(0)) for f in chain],
        [sp.sign(f.LC()) for f in chain],
    )
    def variations(s):
        s = [v for v in s if v]
        return sum(a != b for a, b in zip(s, s[1:]))
    return q.degree(), tuple(variations(s) for s in signs)

def qpoly(co):
    return sp.Poly.from_list(list(reversed(co)), z, domain=sp.ZZ)

degrees, positive, walls, sturms = Counter(), Counter(), Counter(), Counter()
samples = []
candidates = []
cuts = {sp.Rational(-a, 2**k): {-1, 1}
        for a in (1, 3, 5, 7, 9, 15, 31) for k in range(10)}
profile_count = 0
for A, C, AB, BC, CA in product((2, 20), (4, 40), (1, 5, 50),
                                (1, 7, 70), (1, 6, 60)):
    profile = (A, C, AB, BC, CA)
    vals = [gamma((A, t, C, AB, BC, CA)) for t in (3, 4, 5, 6)]
    # Only partial B counts 0,1,2 occur. Along a chain the selected partial
    # B subsets are nested, so their multiplicity has total t-degree <=2.
    # Once B is full there are no further choices from that class.
    cols = []
    for v0, v1, v2, v3 in zip(*vals):
        d2 = v2 - 2*v1 + v0
        co = (2*v0, 2*(v1-v0)-d2, d2)  # coefficients of 2 gamma_i
        assert sum(c*3**i for i, c in enumerate(co)) == 2*v3
        cols.append(co)
    e, d, c, b, a = [sp.Poly.from_list(list(reversed(co)), u, domain=sp.ZZ)
                      for co in cols]
    I = 12*a*e - 3*b*d + c*c
    L = 72*a*c*e + 9*b*c*d - 27*a*d*d - 27*b*b*e - 2*c**3
    disc = (4*I**3-L**2).exquo_ground(27)
    reps = {0, 1}  # boundary t=3, and an interior integer
    for name, f in (("lc", a), ("constant", e), ("disc", disc)):
        assert not f.is_zero, (profile, name)
        degrees[name, f.degree()] += 1
        pos = f.TC() > 0 and all(v >= 0 for v in f.all_coeffs())
        positive[name] += int(pos)
        # When pos holds, Descartes already gives the empty isolation list.
        intervals = [] if pos else f.intervals(inf=0, eps=sp.Rational(1, 8))
        for (lo, hi), mult in intervals:
            walls[name] += 1
            print("critical u", profile, name, (lo, hi), mult, flush=True)
            reps.update(k for k in range(int(sp.ceiling(lo))-1, int(sp.floor(hi))+2)
                        if k >= 0)
    for k in sorted(reps):
        gv = tuple(sum(co[i]*k**i for i in range(3))//2 for co in cols)
        G = qpoly(gv)
        sd, vs = sturm_data(G)
        sturms[sd, vs] += 1
        if G.eval(0) == 0 or vs[0]-vs[1] != sd:
            hp = sp.Poly(sum(v*z**i*(1+z)**(8-2*i) for i, v in enumerate(gv)),
                         z, domain=sp.ZZ)
            hd, hv = sturm_data(hp)
            if hd != hv[0]-hv[1] + int(hp.eval(0) == 0):
                candidates.append(((A, k+3, C, AB, BC, CA), hp.all_coeffs(), hd, hv))
    for cut in list(cuts):
        m, den = int(cut.p), int(cut.q)
        margins = [sum(co[j]*m**i*den**(4-i) for i, co in enumerate(cols))
                   for j in range(3)]
        cuts[cut] &= {s for s in (-1, 1) if s*margins[0] > 0
                      and all(s*v >= 0 for v in margins[1:])}
        if not cuts[cut]:
            del cuts[cut]
    if profile in ((2, 4, 1, 1, 1), (20, 40, 50, 70, 60)):
        samples.append((profile, vals[0], cols))
    profile_count += 1

print("profiles", profile_count, "degree histogram", dict(degrees))
print("shifted-coefficient positivity", dict(positive), "admissible walls", dict(walls))
print("Sturm (square-free degree, variations at -inf,0,+inf)", dict(sturms))
print("profiles (A,C,AB,BC,CA), G at t=3, ascending u-coefficients of 2G:", samples)
triples = [(l, m, r) for l, m, r in combinations(sorted(cuts), 3)
           if -1 in cuts[l] and 1 in cuts[m] and -1 in cuts[r]]
print("simplest certified common cuts:",
      min(triples, key=lambda vs: sum(abs(v.p)+v.q for v in vs)) if triples else None)
print("counterexamples (multiplicities, H descending, square-free degree, variations):",
      candidates)
```
