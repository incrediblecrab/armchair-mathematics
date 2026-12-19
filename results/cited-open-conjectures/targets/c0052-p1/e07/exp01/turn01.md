```python
from collections import Counter
from functools import cache
from math import comb, gcd, lcm
import sympy as sp
from sympy.polys.euclidtools import dup_discriminant

s, q = sp.symbols("s q")

@cache
def transitions(a, r):
    out = []
    for h0 in range(r + 1):
        for h1 in range(r - h0 + 1):
            h = (h0, h1, r - h0 - h1)
            b = tuple(v + r - 2*k for v, k in zip(a, h))
            if min(b) < 0:
                continue
            D = [comb(v+k, k) for v, k in zip(b, h)]
            O = [comb(v+k-1, k-1) if k else 0 for v, k in zip(b, h)]
            A, B, C = [u+v for u, v in zip(D, O)]
            n = A*B*C - O[0]*B*C - A*O[1]*C - A*B*O[2]
            assert n >= 0
            if n:
                out.append((b, n))
    return out

@cache
def raw(w):
    if not w:
        return {(1, 0, 0): 1}
    f = Counter()
    for a, v in raw(w[:-1]).items():
        for b, n in transitions(a, w[-1]):
            f[b] += v*n
    return dict(f)

def reduced(w):
    f = raw(w)
    N = sum(w)
    e = N % 2
    P = {}
    for (a, b, c), v in f.items():
        assert (a % 2, b % 2, c % 2) == (1-e, e, e)
        P[a//2, b//2, c//2] = v
    assert all(P.get((i, k, j)) == v for (i, j, k), v in P.items())
    total, prefix = 1, 0
    for r in w:
        prefix += r
        total *= comb(prefix+r, r)
    assert sum(P.values())*(N+1) == total
    return P

def words(N):
    if not N:
        yield ()
    else:
        for r in range(1, N+1):
            for tail in words(N-r):
                yield (r,) + tail

def mul(a, b):
    c = [0]*(len(a)+len(b)-1)
    for i, u in enumerate(a):
        for j, v in enumerate(b):
            c[i+j] += u*v
    return c

@cache
def basis(i, j, k):
    yz = mul([(-1)**h*comb(j, h) for h in range(j+1)],
             [comb(k, h) for h in range(k+1)])
    return [(h+l, h, comb(i, h)*v)
            for h in range(i+1) for l, v in enumerate(yz) if v]

def line_rows(P):
    d = sum(next(iter(P)))
    R = [[0]*(l+1) for l in range(d+1)]
    for ijk, v in P.items():
        assert sum(ijk) == d
        for l, h, c in basis(*ijk):
            R[l][h] += v*c
    assert R[0] == [sum(P.values())]
    return R

def line_at(R, a, b=1):
    d = len(R)-1
    powers = [a**h*b**(d-h) for h in range(d+1)]
    return [sum(c*u for c, u in zip(row, powers)) for row in R]

def disc(f):
    if len(f) <= 2:
        return 1
    return int(dup_discriminant([sp.ZZ(c) for c in f], sp.ZZ))

@cache
def interpolation(m):
    # Lagrange interpolation in v=q^2 at 0^2,...,m^2.
    columns = []
    L = 1
    for j in range(m+1):
        den, col = 1, [1]
        for k in range(m+1):
            if k != j:
                col = mul(col, [-k*k, 1])
                den *= j*j-k*k
        columns.append((col, den))
        L = lcm(L, abs(den))
    return L, [[col[h]*(L//den) for col, den in columns] for h in range(m+1)]

def exceptional(R):
    d = len(R)-1
    m = d*(d-1)//2
    L, mat = interpolation(m)
    vals = [disc(line_at(R, j)) for j in range(m+1)]
    C = []
    for row in mat:
        x, rem = divmod(sum(u*v for u, v in zip(row, vals)), L)
        assert not rem
        C.append(x)
    assert sum(c*(m+1)**(2*i) for i, c in enumerate(C)) == disc(line_at(R, m+1))
    if any(C):
        # Nonzero discriminant proves H itself is square-free over Q(q).
        g = gcd(*C)
        return {2*i: c//g for i, c in enumerate(C) if c}, d
    H = sp.Poly.from_dict({(d-l, h): c for l, row in enumerate(R)
                            for h, c in enumerate(row) if c}, (s, q), domain=sp.ZZ)
    G = H.exquo(H.gcd(H.diff(s)))
    # Gauss's lemma: the primitive square-free part divides H in Z[q,s].
    # Both leading coefficients in s are constants, so no pole/degree-drop set.
    assert sp.Poly(G.as_expr(), s).LC().is_Integer
    sqd = G.degree(s)
    D = sp.Poly(sp.discriminant(G.as_expr(), s), q, domain=sp.ZZ).primitive()[1]
    assert not D.is_zero
    return {i: int(c) for (i,), c in D.terms()}, sqd

def isolate(D):
    # Descartes gives an exact empty nonzero-real-root list in this common case.
    if all(i % 2 == 0 for i in D) and (min(D.values()) > 0 or max(D.values()) < 0):
        return [(sp.S.Zero, sp.S.Zero)] if min(D) else []
    F = sp.Poly.from_dict({(i,): c for i, c in D.items()}, (q,), domain=sp.ZZ)
    eps = sp.Rational(1, 4)
    while True:
        intervals = [ab for ab, mult in F.intervals(eps=eps)]
        if all(b < c for (_, b), (c, _) in zip(intervals, intervals[1:])):
            return intervals
        eps /= 4

def samples(intervals):
    if not intervals:
        return [sp.S.Zero]
    return ([intervals[0][0]-1] +
            [(b+c)/2 for (_, b), (c, _) in zip(intervals, intervals[1:])] +
            [intervals[-1][1]+1])

def primitive(a):
    g = gcd(*a)
    return [x//g for x in a]

def sturm_ends(f):
    # Positive pseudo-division multipliers preserve Sturm signs.
    A = primitive(f)
    B = primitive([v*(len(A)-1-i) for i, v in enumerate(A[:-1])])
    chain = [A, B]
    while len(B) > 1:
        R = A[:]
        while R and len(R) >= len(B):
            u, v = abs(B[0]), R[0]*(1 if B[0] > 0 else -1)
            R = [u*c - (v*B[i] if i < len(B) else 0) for i, c in enumerate(R)]
            while R and not R[0]:
                R.pop(0)
            if R:
                R = primitive(R)
        assert R, "square-free factor expected"
        A, B = B, [-c for c in R]
        chain.append(B)
    def variations(direction):
        signs = [(1 if p[0] > 0 else -1)*direction**(len(p)-1) for p in chain]
        return sum(a != b for a, b in zip(signs, signs[1:]))
    return variations(-1), variations(1)

def root_data(f, known_simple=False):
    if len(f) == 1:
        return 0, []
    if known_simple:
        factors = [(f, 1)]
    else:
        p = sp.Poly.from_list(f, gens=s, domain=sp.ZZ)
        factors = [([int(c) for c in g.all_coeffs()], m) for g, m in p.sqf_list()[1]]
    data = [(m, len(g)-1, *sturm_ends(g)) for g, m in factors]
    return sum(m*(a-b) for m, _, a, b in data), data

def test_line_family(P):
    R = line_rows(P)
    d = len(R)-1
    D, sqd = exceptional(R)
    I = isolate(D)
    tests = []
    for u in samples(I):
        a, b = map(int, sp.fraction(u))
        f = line_at(R, a, b)
        count, data = root_data(f, known_simple=(d == sqd))
        tests.append((u, count, data))
        if count < d:
            return (len(I), max(D), sqd), (u, list(reversed(f)), data, I, D)
    return (len(I), max(D), sqd), None

def test_suffixes(w):
    totals = Counter()
    first = None
    by_size = []
    for n in range(9):
        before = totals.copy()
        for suffix in words(n):
            v = w + suffix
            P = reduced(v)
            totals["words"] += 1
            for i in sorted({i for i, j, k in P}):
                coeff = [P.get((i, j, sum(v)//2-i-j), 0)
                         for j in range(sum(v)//2-i+1)]
                while not coeff[-1]:
                    coeff.pop()
                count, data = root_data(coeff[::-1])
                totals["nonzero_slices"] += 1
                totals["degree"] += len(coeff)-1
                totals["real_with_mult"] += count
                if count < len(coeff)-1:
                    totals["bad_slices"] += 1
                    if first is None:
                        first = (v, i, coeff, count, data)
        by_size.append(dict(totals-before))
    print("SUFFIX TOTALS", dict(totals), "by appended size 0..8", by_size)
    print("FIRST CONJECTURE COUNTEREXAMPLE (word,i,ascending coefficients,real count,"
          " [(multiplicity,factor degree,V(-inf),V(+inf))])", first, flush=True)

def run():
    assert reduced((2, 2)) == {(1,1,0):3, (1,0,1):3, (0,2,0):1,
                                (0,1,1):10, (0,0,2):1}
    for N in range(1, 13):
        seen = {}
        roots_hist = Counter()
        disc_degrees = Counter()
        sqdegrees = Counter()
        words_tested = 0
        for w in words(N):
            P = reduced(w)
            key = tuple(sorted(P.items()))
            if key not in seen:
                summary, failure = test_line_family(P)
                if failure is not None:
                    u, coeff, data, brackets, D = failure
                    print("FIRST FAIL (in increasing N then lexicographic order)", w,
                          "prior words at this N", words_tested, "degree", N//2,
                          "q", u, "ascending integer line coefficients (den(q)^degree H)", coeff,
                          "Sturm factors (multiplicity,degree,V-,V+)", data,
                          "exceptional q brackets", brackets,
                          "primitive discriminant powers:coefficients", D, flush=True)
                    test_suffixes(w)
                    return
                seen[key] = summary
            nr, dd, sd = seen[key]
            roots_hist[nr] += 1
            disc_degrees[dd] += 1
            sqdegrees[sd] += 1
            words_tested += 1
        assert words_tested == 2**(N-1)
        print("PASS N", N, "words", words_tested, "distinct P", len(seen),
              "exceptional real q count:words", dict(roots_hist),
              "discriminant degree:words", dict(disc_degrees),
              "square-free degree:words", dict(sqdegrees), flush=True)
    print("ALL 4095 WORDS PASSED", flush=True)

run()
```
