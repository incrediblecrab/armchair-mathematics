```python
from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import combinations, combinations_with_replacement, permutations, product
from math import comb, prod
import sympy as sp

edges = tuple(combinations(range(4), 2))
t = sp.Symbol("t")

def orbits(k, a):
    maps = [
        tuple(edges.index(tuple(sorted((p[i], p[j])))) for i, j in edges)
        for p in permutations(range(4)) if set(p[:a]) == set(range(a))
    ]
    out = Counter()
    for seq in combinations_with_replacement(range(6), k):
        n = tuple(seq.count(i) for i in range(6))
        out[max(tuple(n[j] for j in m) for m in maps)] += 1
    assert sum(out.values()) == comb(k + 5, 5)
    return sorted(out, reverse=True)

@cache
def subprofiles(v):
    return tuple(
        (u, prod(comb(x, y) for x, y in zip(v, u)))
        for u in product(*(range(x + 1) for x in v))
    )

def augmented(j, groups):
    # Prop. 4.6; range-add multiplication by 1+x+...+x^gap.
    diff = [0] * (j + 2)
    for (i, f), m in groups.items():
        gap = j - i
        assert gap > 0
        sign_m = m if gap % 2 else -m
        for e, c in enumerate(f):
            v = sign_m * c
            diff[e] += v
            diff[e + gap + 1] -= v
    for e in range(1, j + 1):
        diff[e] += diff[e - 1]
    return tuple(diff[:-1])

boolean = [(1,)]
for j in range(1, 13):
    boolean.append(augmented(j, {(i, boolean[i]): comb(j, i) for i in range(j)}))

def compute(k, n, s):
    b = tuple(2*k + z for z in s)
    r = 4*k
    R = {}
    mu = 0
    for v, m in subprofiles(b):
        size = sum(v)
        # All terms with three types are dominated by the full-set term.
        j = min(size, r, 2*k + size - max(v),
                min(3*k + z + size - v[i] - v[h]
                    for (i, h), z in zip(edges, n)))
        R[v] = j
        if j == r:
            mu += (-1)**size * m
    old = {}
    for v, j in R.items():  # coordinatewise subprofiles precede v
        if any(R[v[:i] + (v[i]+1,) + v[i+1:]] == j
               for i in range(4) if v[i] < b[i]):
            continue
        if sum(v) == j:
            old[v] = (j, boolean[j])
            continue
        g = Counter()
        for u, m in subprofiles(v):
            key = old.get(u)
            if key is not None:
                g[key] += m
        f = augmented(j, g)
        old[v] = (j, f)
        if v == b:
            h, xh = list(f), list(f)
            for (i, fi), m in g.items():
                gap = r - i
                w = (-1)**gap * m
                for e, c in enumerate(fi):
                    h[e + gap] += w*c
                    xh[e] += w*c
            assert h[-1] == xh[0] == 0 and h[:-1] == xh[1:]
            h = tuple(h[:-1])
            assert h == h[::-1] and h[0] == (-1)**r * mu
            residual = list(h)
            gamma = []
            for l in range((r-1)//2 + 1):
                c = residual[l]
                gamma.append(c)
                for e in range(r-2*l):
                    residual[l+e] -= c * comb(r-1-2*l, e)
            assert not any(residual)
            return h, tuple(gamma)
    raise AssertionError("top flat missing")

def variations(seq):
    seq = [int(sp.sign(v)) for v in seq if v]
    return sum(a != b for a, b in zip(seq, seq[1:]))

def sturm(g):
    G = sp.Poly.from_list(list(reversed(g)), t, domain=sp.QQ)
    P = G.exquo(G.gcd(G.diff()))
    seq = P.sturm()
    return (P.degree(), variations([(-1)**f.degree()*f.LC() for f in seq]),
            variations([f.eval(0) for f in seq]), variations([f.LC() for f in seq])), P

def evaluate(g, q):
    a, b = q.numerator, q.denominator
    return sum(c*(-a)**i*b**(len(g)-1-i) for i, c in enumerate(g))

def simple_between(lo, hi):
    for den in range(1, 100001):
        q = Fraction((lo*den).__floor__()+1, den)
        if q < hi:
            return q
    return (lo + hi)/2

def features(k, a, n):
    return [1] + [sum(z == j and int(u < a) + int(v < a) == ell
                      for (u, v), z in zip(edges, n))
                  for ell in range(3) for j in range(1, k+1)]

for k in (2, 3):
    d = 2*k-1
    rows = []
    summary = Counter()
    by_a = {}
    isol = {}
    for a in range(3):
        s = (2,)*a + (0,)*(4-a)
        ns = orbits(k, a)
        group = []
        for n in ns:
            h, g = compute(k, n, s)
            if g not in isol:
                sig, P = sturm(g)
                if sig != (d, d, 0, 0) or min(g) <= 0:
                    print("EXCEPTION", k, n, s, h, g, sig, flush=True)
                intervals = P.intervals(eps=sp.Rational(1, 10**8))
                bounds = [(Fraction(-hi), Fraction(-lo))
                          for (lo, hi), mult in reversed(intervals)]
                isol[g] = sig, bounds
            summary[isol[g][0]] += 1
            rows.append((a, n, h, g))
            group.append((n, g))
        by_a[a] = group
        print("k, s, orbit count, distinct H:", k, s, len(ns), len(set(g for n,g in group)), flush=True)
    print("k, total distinct H, (deg P,V-inf,V0,V+inf):", k, len(isol), dict(summary))
    for selector in (lambda n: max(n)==k, lambda n: max(n)==1):
        a,n,h,g = next(row for row in rows if row[0]==2 and selector(row[1]))
        print("example k,n,s,H*,G:", k, n, (2,2,0,0), h, g)
    if set(summary) == {(d,d,0,0)}:
        ranges = [(min(val[1][i][0] for val in isol.values()),
                   max(val[1][i][1] for val in isol.values())) for i in range(d)]
        print("q=-t outer root bands, endpoints in millionths:",
              [(int((lo*10**6).__floor__()), int((hi*10**6).__ceil__())) for lo,hi in ranges])
        if all(ranges[i][1] < ranges[i+1][0] for i in range(d-1)):
            cuts = [simple_between(ranges[i][1], ranges[i+1][0]) for i in range(d-1)]
            margins = [min((-1)**i * evaluate(g,q) for g in isol) for i,q in enumerate(cuts,1)]
            assert min(margins) > 0
            print("common q cuts:", list(map(str,cuts)), "minimum signed cleared evaluations:", margins)
        else:
            print("no separated bands at this isolation precision")
    # Check whether endpoint-type counts suffice to encode the entire output table.
    for a, group in by_a.items():
        A = sp.Matrix([features(k,a,n) for n,g in group])
        Y = sp.Matrix([list(g) for n,g in group])
        cols = A.rref()[1]
        A = A[:,list(cols)]
        piv = list(A.T.rref()[1])
        W = A[piv,:].inv()*Y[piv,:]
        print("endpoint-additive encoding k,a,columns,verified:", k,a,cols,A*W==Y)
        if A*W == Y:
            print("encoding weights:", [tuple(W.row(i)) for i in range(W.rows)])
    print("END", k, flush=True)
```
