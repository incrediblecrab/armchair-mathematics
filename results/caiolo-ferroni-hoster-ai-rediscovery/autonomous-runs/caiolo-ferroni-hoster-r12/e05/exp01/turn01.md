```python
from itertools import accumulate, combinations
from math import comb, factorial, gcd
from functools import reduce
from fractions import Fraction
from random import Random
import sympy as sp

x = sp.Symbol("x")

def gamma_of(h):
    D = len(h) - 1
    assert h == h[::-1]
    g = []
    for j in range(D // 2 + 1):
        g.append(h[j] - sum(c * comb(D - 2*i, j - i) for i, c in enumerate(g)))
    return tuple(g)

def expand(g, D):
    h = [0] * (D + 1)
    for i, c in enumerate(g):
        for j in range(D - 2*i + 1):
            h[i+j] += c * comb(D - 2*i, j)
    return h

def profile(b):
    # Return n! times the contribution of one maximal flag with increments b.
    r = len(b)
    s = [0, *accumulate(b)]
    W = [[1]]
    for j in range(1, r+1):
        final = int(j == r)
        D = j - final
        delta = [0] * (D+2)
        orders = 1
        for i in reversed(range(j)):
            # orders = (s[j]-s[i])! times the greedy gap probability.
            orders *= b[i] * (factorial(s[j]-s[i]-1) // factorial(s[j]-s[i+1]))
            weight = comb(s[j], s[i]) * orders
            shift = j-i+1-final
            for t, c in enumerate(W[i]):
                v = weight*c
                delta[t] -= v
                delta[t+shift] += v
        W.append(list(accumulate(delta[:-1])))
    return gamma_of([(-1)**r * c for c in W[-1]])

def exact_div(v, m):
    assert all(c % m == 0 for c in v)
    return tuple(c//m for c in v)

def model(n):
    f = factorial(n)
    p = profile([1]*(n-4) + [4])
    q = {k: profile([1]*(n-k-2) + [2] + [1]*(k-3) + [3])
         for k in range(3, n-1)}
    four = [factorial(n-4)*v for v in p]
    base = exact_div([comb(n, 4)*v for v in four], f)
    diff = {}
    for ell in q:
        bad4 = comb(ell, 4) + comb(ell, 3)*(n-ell)
        row = [-bad4*v for v in four]
        for k in range(3, ell+1):
            count = (factorial(n-k-2) * (factorial(k)//6)
                     * comb(ell, k) * comb(n-ell, 2))
            for j, v in enumerate(q[k]):
                row[j] += count*v
        diff[ell] = exact_div(row, f)
    return [p, *q.values()], base, diff

def at_neg(g, u, v):
    z, m = g[-1], 1
    for a in reversed(g[:-1]):
        m *= v
        z = -u*z + a*m
    return z

def separators(rows, n):
    # Start at 0, end at -infinity. Every sign comparison is integral.
    rows = list({tuple(c//a for c in g) for g in rows
                 for a in [reduce(gcd, g)] if a})
    if not rows or any(g[0] <= 0 or g[-1] <= 0 for g in rows):
        return None
    d = len(rows[0])-1
    if d <= 1:
        return []
    for width in (1, 4, 16):
        cuts = []
        want = -1
        for e in range(-n-4, n+5):
            for m in range(width, 2*width):
                t = Fraction(m << max(e, 0), width << max(-e, 0))
                if all(want*at_neg(g, t.numerator, t.denominator) > 0 for g in rows):
                    cuts.append(-t)
                    want = -want
                    if len(cuts) == d-1:
                        return cuts
    return None

def mixed(n, sizes, seed):
    blocks = [tuple(range(sizes[0]))]
    if len(sizes) == 2:
        a, b = sizes
        blocks.append((0, *range(a, a+b-1)))
    used = {p for B in blocks for p in combinations(B, 2)}
    yield tuple(blocks)
    triples = list(combinations(range(n), 3))
    Random(seed).shuffle(triples)
    for T in triples:
        pairs = tuple(combinations(T, 2))
        if used.isdisjoint(pairs):
            blocks.append(T)
            used.update(pairs)
            yield tuple(blocks)

def get_g(blocks, base, diff):
    return tuple(c + sum(diff[len(B)][j] for B in blocks) for j, c in enumerate(base))

def literal_check(n, blocks, h):
    # Independently enumerate dual flats from the dual rank oracle and solve A H*=Z.
    N = 1 << n
    E = N-1
    masks = [sum(1 << i for i in B) for B in blocks]
    def primal(S):
        k = S.bit_count()
        return k if k <= 2 else (2 if any(S & ~L == 0 for L in masks) else 3)
    rk = [S.bit_count() + primal(E^S) - 3 for S in range(N)]
    flats = [S for S in range(N)
             if all(rk[S | (1 << i)] > rk[S] for i in range(n) if not S >> i & 1)]
    above = {S: [(T, rk[T]-rk[S]) for T in flats if T != S and T & S == S]
             for S in flats}
    r = rk[E]
    for v in range(r):
        A = [(-1)**j * sum(v**i for i in range(j+1)) for j in range(r+1)]
        H = {}
        for S in reversed(flats):
            H[S] = (-v)**(r-rk[S]) - sum(A[j]*H[T] for T, j in above[S])
        assert H[0] == sum(c*v**i for i, c in enumerate(h))
    return len(flats)

sample = ((0,1,2,3,4,5), (0,6,7,8), (1,6,9), (2,7,10),
          (3,8,11), (4,9,10), (5,9,11))
for n in [*range(6, 33), 36, 40]:
    rows, base, diff = model(n)
    cuts = separators(rows, n)
    examples = {}
    paths = 0
    a = max(3, n//2)
    for sizes in [(n-2,), (a,), (a, max(3,n//3)), (n-2,3)]:
        for seed in (73, 313):
            for blocks in mixed(n, sizes, seed):
                paths += 1
                sig = tuple(sorted(map(len, blocks)))
                if sig not in examples:
                    examples[sig] = blocks
    if n == 12:
        examples[tuple(sorted(map(len, sample)))] = sample
    actual = {get_g(B, base, diff): B for B in examples.values()}
    actual_cuts = cuts if cuts is not None else separators(actual, n)
    fallback = 0
    if actual_cuts is None:
        for g, B in actual.items():
            if separators([g], n) is not None:
                continue
            fallback += 1
            h = expand(g, n-4)
            P = sp.Poly.from_list(h[::-1], x).sqf_part()
            nr = P.count_roots(-sp.oo, sp.oo)
            if nr < P.degree():
                print("HIT: n, labeled blocks, ascending H, square-free degree, Sturm real count:",
                      n, B, h, P.degree(), nr, flush=True)
                break
        else:
            print("n", n, "no common grid cuts; all actual passed; Sturm fallbacks", fallback,
                  "packing prefixes", paths, "distinct polynomials", len(actual), flush=True)
            continue
        break
    assert all(len(g)-1 == (n-4)//2 and g[0] > 0 and g[-1] > 0 and
               all((-1)**j * at_neg(g, -t.numerator, t.denominator) > 0
                   for j, t in enumerate(actual_cuts, 1)) for g in actual)
    print("n", n, "profiles", len(rows), "all-profile certificate", cuts is not None,
          "packing prefixes", paths, "distinct polynomials", len(actual),
          "cuts" if n in (12,24,40) else "",
          ",".join(map(str, actual_cuts)) if n in (12,24,40) else "", flush=True)
    if n == 12:
        g = get_g(sample, base, diff)
        h = expand(g, n-4)
        P = sp.Poly.from_list(h[::-1], x).sqf_part()
        print("checkpoint: flats, ascending gamma, ascending H, sqf degree, Sturm negative and positive:",
              literal_check(n, sample, h), g, h, P.degree(),
              P.count_roots(-sp.oo, 0), P.count_roots(0, sp.oo), flush=True)
```
