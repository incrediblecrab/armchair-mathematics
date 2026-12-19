```python
from math import comb, perm
from fractions import Fraction
import sympy as sp

def katona_table(s, H):
    # Entry a is L(s+2a,a); b is its last binomial coefficient.
    out, b = [1], 1
    for a in range(1, H + 1):
        extra, rem = divmod((s - 1) * b, a)
        assert not rem
        out.append(4 * out[-1] + extra)
        b, rem = divmod(b * (s + 2*a) * (s + 2*a - 1), a * (s + a))
        assert not rem
    return out

def L(d, h):
    b = total = 1
    for i in range(1, h + 1):
        b = b * (d - i + 1) // i
        total += b
    return total

cases = []
for t in (1, 2, 4, 8, 16):
    e, k = 601*t, 200*t
    q, H = e - 2*k + 1, k + 3
    A, B = katona_table(4, H), katona_table(q, H)
    # Both placements of the one free coordinate give the same cardinality.
    products = [2*A[a]*B[H-a] for a in range(H+1)]
    M = max(products)
    C = comb(e, k)
    base = 794 * L(e, k-1)
    star = 794 * comb(e-1, k-1)
    P0 = products[4]
    assert base + star == P0
    U = Fraction(P0) + Fraction(165*C, 601)
    winners = [4+2*a for a, v in enumerate(products) if v == M]
    print("t", t, "maximizing even prefix dimensions", winners,
          "U>M", U > M, "floor(10^6*(U-M)/C)", (10**6*(U-M))//C,
          "M=P0", M == P0)
    cases.append((t, e, k, C, base, star, M, U))

# Certificate for the weighted independent-set search:
# sample a disjoint hole set J by first drawing its size j with probability
# C(12,j)/794, then drawing it uniformly among j-sets disjoint from I.
# This Markov matrix is reversible for uniform holes. Compute its spectrum
# exactly using orbit quotients for the stabilizer of a fixed a-set.
# Every eigenvalue occurs in one of these quotients: average an eigenvector
# over the stabilizer of a vertex where it is nonzero.
def choose(n, j):
    return comb(n, j) if 0 <= j <= n else 0

prefix_eigs = set()
x = sp.Symbol("x")
for a in range(5):
    states = [(i, u) for i in range(5) for u in range(min(i, a)+1)]
    mass = [comb(a, u)*comb(12-a, i-u) for i, u in states]
    P = sp.Matrix([
        [sp.Rational(comb(12,j)*choose(a-u,v)*choose(12-a-i+u,j-v),
                     794*comb(12-i,j)) for j, v in states]
        for i, u in states
    ])
    assert all(sum(P.row(i)) == 1 for i in range(len(states)))
    D = sp.diag(*mass)
    assert D*P == P.T*D
    for poly, mult in sp.factor_list(P.charpoly(x).as_expr())[1]:
        h = sp.Poly(poly, x)
        assert h.degree() == 1
        prefix_eigs.add(-h.nth(0)/h.nth(1))
print("prefix spectrum (distinct)", sorted(prefix_eigs))
assert min(prefix_eigs) >= -sp.Rational(200, 401)

for t, e, k, C, base, star, M, U in cases:
    for r in range(1, 5):
        masks = range(1 << r)
        weights = [comb(e-r, k-S.bit_count()) for S in masks]
        assert sum(weights) == C
        # Trace of a uniformly random k-set disjoint from the current k-set.
        Q = []
        for R in masks:
            free = r - R.bit_count()
            Q.append([
                Fraction(0) if R&S else
                Fraction(perm(k, S.bit_count()) * perm(e-2*k, free-S.bit_count()),
                         perm(e-k, free))
                for S in masks
            ])
        assert all(weights[R]*Q[R][S] == weights[S]*Q[S][R]
                   for R in masks for S in masks)
        for V in masks:
            h = V.bit_count()
            c = Fraction(perm(k, h), perm(e-k, h))
            for R in masks:
                assert sum(Q[R][S] for S in masks if S&V == V) == (0 if R&V else c)
        # In the inclusion-monomial basis this gives diagonal entries
        # (-1)^h (k)_h/(e-k)_h by inclusion-exclusion.
        lo = min(Fraction((-1)**h * perm(k,h), perm(e-k,h)) for h in range(r+1))
        assert lo == -Fraction(k, e-k)
        # The tensor kernel P x Q is supported on conflicts, including loops.
        # Its least eigenvalue is lo, since both factors' spectra lie in [lo,1].
        # The weighted Hoffman bound is attained by all types with 1 in R.
        cap = 794*C*(-lo)/(1-lo)
        witness = 794*sum(weights[R] for R in masks if R&1)
        assert cap == witness == star and base + cap <= M
    print("t", t, "r=1,2,3,4 exact boundary maxima all 794*C(e-1,k-1);",
          "strict hits 0")
```
