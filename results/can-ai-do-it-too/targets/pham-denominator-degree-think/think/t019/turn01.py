from functools import lru_cache
from itertools import product
import json

from sympy import Poly, ZZ, symbols

x = symbols("x")


def poly(coeffs):
    return Poly.from_list(coeffs[::-1], x, domain=ZZ)


ZERO, ONE, ONE_MINUS_X = poly([0]), poly([1]), poly([1, -1])


def block(word):
    # At phase r of a root with M=k|P| rows before dropping zeros,
    # original row i has size M+r-1-d_i, where d_i=i-bit_i.
    # Initial length is M-1+bit_(r-1), so the first move requires
    # d_i <= d_(r-1)+2. An untouched row grows by one per move, and
    # the new length equals the size just played, giving the same
    # inequality at every subsequent step. At fixed depth t, d can
    # advance by at most 2t; newly created rows have size at most t
    # and cannot be played as k tends to infinity.
    d = tuple(i - int(b == "B") for i, b in enumerate(word, 1))
    sites = sorted(set(d))
    exit_site = d[-1]

    # The hole after the exit can be crossed only from the exit to
    # the next entrance. We use seams with a singleton on at least
    # one side, so after returning left one cannot cross again.
    @lru_cache(None)
    def paths(rem, last):
        n = sum(rem)
        f = [1] + [0] * n  # local words, including the empty word
        c = [0] * (n + 1)  # local words with a marked crossing time
        for j, h in enumerate(sites):
            if h > last + 2:
                break
            if rem[j]:
                # Equal-sized rows give one inverse, not rem[j] inverses.
                rest = rem[:j] + (rem[j] - 1,) + rem[j + 1:]
                a, b = paths(rest, h)
                for k in range(len(a)):
                    f[k + 1] += a[k]
                    c[k + 1] += b[k]
        if last == exit_site:
            # Insert a nonempty right-hand path here. On return, every
            # remaining local row is eligible, just as it is at the exit.
            c = [u + v for u, v in zip(c, f)]
        return f, c

    rem = tuple(d.count(h) for h in sites)
    last = -1  # preceding block ends with B at row index 0
    sum_f = sum_c = ZERO
    for i, h in enumerate(d):
        f, c = map(poly, paths(rem, last))
        if i == 0:
            full_f, full_c = f, c
        sum_f += f
        sum_c += c
        j = sites.index(h)
        rem = rem[:j] + (rem[j] - 1,) + rem[j + 1:]
        last = h
    paths.cache_clear()
    return full_f, full_c, sum_f, sum_c


def reduced_h(f, c, sum_f, sum_c):
    # The nonempty full-block continuation Y satisfies Y=f-1+cY.
    # At an arbitrary root offset the unrestricted series is F+C*Y.
    # Summing these counts at depth t counts each state of level <=t
    # once: its length-t forward path fixes its starting cycle root.
    # Multiplication by 1-x therefore gives the exact-level series H.
    den = ONE - c
    num = ONE_MINUS_X * (sum_f * den + sum_c * (f - ONE))
    g = num.gcd(den)
    num, den = num.exquo(g), den.exquo(g)
    if den.eval(0) == -1:
        num, den = -num, -den
    assert den.eval(0) == 1
    return num, den


def minimum_length(known_length):
    # Exact finite minimality check, independent of the construction.
    # Every mixed primitive word of length >=3 has a BB or WW, hence
    # a B|W seam with a singleton exit (BB|W) or entrance (B|WW).
    for p in range(3, known_length):
        for letters in product("BW", repeat=p):
            w = "".join(letters)
            rotations = [w[i:] + w[:i] for i in range(p)]
            if any(v <= w for v in rotations[1:]):
                continue  # select each primitive necklace exactly once
            v = next(v for v in rotations
                     if v[-1] == "B" and v[0] == "W"
                     and (v[-2] == "B" or v[1] == "W"))
            if reduced_h(*block(v))[1].degree() != p:
                return p
    return known_length


def main():
    a, b = "WWBBB", "WWWBB"
    f, c, sa, ta = block(a)
    fb, cb, sb, tb = block(b)
    assert (f, c) == (fb, cb)
    assert c == poly([0, 0, 0, 2, 6, 9])

    # The same full-block equation holds at every seam, regardless of
    # block order. Only the sums over internal root offsets depend on m.
    def family(m):
        return reduced_h(f, c, (m - 1) * sa + sb, (m - 1) * ta + tb)

    # No cancellation for any m>=2: modulo Q=1-c the numerator is
    # (1-x)*((m-1)*ta+tb)*(f-c). The irreducible Q divides none of
    # these: the middle factor has degree 5 but zero constant term.
    q = ONE - c
    assert q.is_irreducible and 0 <= (f - c).degree() < q.degree()
    assert all(t.eval(0) == 0 and t.degree() == 5 and t.LC() > 0
               for t in (ta, tb))
    m = 10**6
    _, den = family(m)
    assert family(2)[1] == den == q
    smallest = minimum_length(2 * len(a))
    print(json.dumps({
        "violates": bool(den.degree() != 5 * m),
        "parameters": f"m={m}, |P|={5*m}",
        "value": (f"reduced denominator={den.as_expr()}; degree={den.degree()}; "
                  f"minimum violating length={smallest}"),
        "construction": f"Cyclic concatenation of {m-1} copies of {a} and one {b}."
    }))


if __name__ == "__main__":
    main()
