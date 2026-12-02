import json
from functools import lru_cache
from itertools import product

from sympy import Poly, ZZ, symbols

x = symbols("x")
X = Poly(x, x, domain=ZZ)
ONE = X**0
ZERO = ONE - ONE


def block_stats(word):
    # The preceding block ends two depth units below this block's minimum.
    # For a repeated block, the cut must have a singleton on at least one
    # side. In the mixed family below, both sides are singletons.
    assert word[0] == "W" and word[-1] == "B"
    assert word[1] == "W" or word[-2] == "B"
    h = tuple(i - int(b == "B") for i, b in enumerate(word))
    end = h[-1]

    # For a rotation starting at s in a necklace power of length M, row i
    # initially has size M-1+s-h[i], and the length is M-1+b[s-1].
    # Thus the first move needs h[i] <= h[s-1]+2. Each surviving row then
    # gains one, and the new length equals the size just played, giving
    # the same inequality at every move. At fixed depth k only the first
    # O(k) original rows can qualify; newly created ones have size <= k
    # and cannot qualify as M tends to infinity.
    @lru_cache(None)
    def rec(prev, rest):
        # a: paths staying in this block, including the empty path.
        # t: local weights of paths visiting the right side. Such a path
        # splits uniquely into a local prefix ending at 'end', a nonempty
        # right-side path, and a local suffix. A second forward crossing
        # would have to reuse the singleton endpoint.
        n = len(rest)
        a = [1] + [0] * n
        t = [0] * (n + 1)
        for j, d in enumerate(rest):
            if d > prev + 2:
                break
            if j and d == rest[j - 1]:
                continue  # Equal-sized rows give one reverse move.
            aa, tt = rec(d, rest[:j] + rest[j + 1:])
            for k in range(n):
                a[k + 1] += aa[k]
                t[k + 1] += tt[k]

        if prev == end:
            # Cross now. On returning from the right, every remaining
            # local depth is available as a first move, just as in a.
            t = [v + w for v, w in zip(t, a)]
        return a, t

    def poly(coeffs):
        return Poly.from_list(coeffs[::-1], x, domain=ZZ)

    rows = [tuple(map(poly, rec(h[i - 1] if i else -2, h[i:])))
            for i in range(len(h))]
    rec.cache_clear()
    # Complete-block nonempty paths satisfy F = A + T*F_next.
    # Summing all root phases in this block gives L + R*F_next.
    return (rows[0][0] - ONE, rows[0][1],
            sum((a for a, t in rows), ZERO),
            sum((t for a, t in rows), ZERO))


def reduced_h(A, T, L, R):
    # When all complete blocks have the same A,T, iteration gives
    # F = A/(1-T), since T has zero constant term. The unpruned root
    # sum is L+R*F. Paths starting with a cycle edge form exactly one
    # shifted copy of that sum, so pruning multiplies it by 1-x.
    den = ONE - T
    num = (ONE - X) * (L * den + R * A)
    g = num.gcd(den)
    num, den = num.exquo(g), den.exquo(g)
    return (-num, -den) if den.eval(0) < 0 else (num, den)


def least_deficient_length(upper):
    # Exact finite minimality check only; not used to select the family.
    # Every mixed primitive word of length >=3 is nonalternating, so it
    # has a B|W cut with either a preceding B or a following W.
    for p in range(3, upper):
        for letters in product("BW", repeat=p):
            w = "".join(letters)
            rotations = {w[i:] + w[:i] for i in range(p)}
            if len(rotations) != p or w != min(rotations):
                continue
            block = next(r for r in rotations
                         if r[0] == "W" and r[-1] == "B"
                         and (r[1] == "W" or r[-2] == "B"))
            if reduced_h(*block_stats(block))[1].degree() < p:
                return p
    return upper


U, V = "WWBBB", "WWWBB"
A, T, Lu, Ru = block_stats(U)
Av, Tv, Lv, Rv = block_stats(V)
assert (A, T) == (Av, Tv)
D = ONE - T
assert D == ONE - 2*X**3 - 6*X**4 - 9*X**5
# D has a root in (0,1), where R*A is strictly positive for every
# mixture. Irreducibility therefore rules out cancellation for all m.
assert D.is_irreducible and D.eval(1) < 0


def family(m):
    return reduced_h(A, T, (m - 1)*Lu + Lv, (m - 1)*Ru + Rv)


assert family(2)[1].degree() < 10
least = least_deficient_length(10)
m = 10**6
num, den = family(m)
degree = int(den.degree())
print(json.dumps({
    "violates": degree != 5*m,
    "parameters": f"m={m}, |P|={5*m}",
    "value": (f"reduced H_P = ({num.as_expr()})/({den.as_expr()}); "
              f"denominator degree={degree}; least deficient length={least}"),
    "construction": f"In cyclic order concatenate {m-1} copies of {U} and one {V}."
}))
