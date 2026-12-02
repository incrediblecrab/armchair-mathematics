import json
from functools import lru_cache
from itertools import product

from sympy import Poly, ZZ, symbols

x = symbols("x")
X = Poly(x, x, domain=ZZ)
ZERO, ONE = X * 0, X**0


def block_stats(word):
    """Return entrance A,B and phase sums C,E for g_j = A_j + B_j*G_next."""
    # At reverse depth t, a surviving original row of key q has size M-q+t,
    # M=k|P|. Playing it sets the new length to M-q+t. Thus the next key r
    # is legal iff M-r+t+1 >= M-q+t-1. Initially the last key is -b_last.
    # At fixed depth d, reached keys are <=2d, whereas newly created rows
    # have size <=d. For M>4d+4 they cannot be played. Hence the key rule
    # counts exact limiting paths, not an extrapolation from finite data.
    s = (-(word[-1] == "B"),) + tuple(
        i - (b == "B") for i, b in enumerate(word, 1)
    )
    gate = s[-1]
    # The preceding bit is B and the following bit W. The two keys on
    # either side of the singleton gate therefore differ by 3.
    assert word[-2] == "B" and word[0] == "W"

    @lru_cache(None)
    def paths(rows, last, use_gate):
        # Without the gate, only old rows can be used. With it, every path
        # splits uniquely as: old prefix, gate, future path, old suffix.
        # Once the suffix starts, the gap of 3 prevents returning. Its first
        # key is unrestricted even if the future path was empty. Omit the
        # independent future path here: its factor is precisely G_next.
        if not use_gate:
            result = ONE
        elif gate <= last + 2:
            result = X * paths(rows, gate, False)
        else:
            result = ZERO

        children = ZERO
        for i, q in enumerate(rows):
            if q > last + 2:
                break
            if i and q == rows[i - 1]:
                continue  # Equal-sized rows give the same reverse move.
            children += paths(rows[:i] + rows[i + 1:], q, use_gate)
        return result + X * children

    a, b = zip(*(
        (paths(s[j + 1:-1], s[j], False), paths(s[j + 1:-1], s[j], True))
        for j in range(len(word))
    ))
    paths.cache_clear()
    return a[0], b[0], sum(a, ZERO), sum(b, ZERO)


def reduced_fraction(a, b, c, e):
    # Identical entrance equations G_i=a+b*G_{i+1}, b(0)=0, give G=a/(1-b).
    # At unpruned depth d, every state of level <=d occurs exactly once:
    # its forward trajectory of length d is unique. Multiply by 1-x to
    # count exact levels as in D_{P^k}.
    den = ONE - b
    num = (ONE - X) * (c * den + e * a)
    common = den.gcd(num)
    num, den = num.exquo(common), den.exquo(common)
    if den.eval(0) == -1:
        num, den = -num, -den
    assert den.eval(0) == 1
    return num, den


def first_violating_length(upper):
    # Exhaustion only for minimality, below the already-proved witness.
    for n in range(3, upper):
        for letters in product("BW", repeat=n):
            w = "".join(letters)
            if any(w[i:] + w[:i] <= w for i in range(1, n)):
                continue  # Keep just the least rotation of each primitive word.
            # A cyclic B?W must exist: otherwise b_i <= b_{i+2} everywhere,
            # hence equality everywhere, giving period dividing 2.
            j = next(i for i in range(n)
                     if w[i - 1] == "B" and w[(i + 1) % n] == "W")
            a, b, _, e = block_stats(w[j + 1:] + w[:j + 1])
            den = ONE - b
            assert den.degree() == n  # Removing all rows in order attains n.
            # Modulo den the numerator is (1-x)*e*a. A common factor is
            # therefore necessary and sufficient for a degree deficit.
            if den.gcd((ONE - X) * e * a).degree() > 0:
                return n
    return upper


def main():
    u, v = "WBBBW", "WWBBW"
    a, b, cu, eu = block_stats(u)
    av, bv, cv, ev = block_stats(v)

    # Low-key words have length enumerator L. For a word of length h there
    # are h places to insert key 3 after a nonempty prefix. Key 5, if used,
    # must immediately follow 3 before any remaining low keys are played.
    low = ONE + 2*X + 3*X**2 + 3*X**3
    insert_three = X**2 * low.diff()
    assert a == av == low + insert_three
    assert b == bv == X * insert_three

    # Uniformly in m: 1-b has a root in (0,1), where (1-x)*e*a is positive.
    # Thus its irreducibility rules out even partial cancellation.
    assert (ONE - b).is_irreducible

    def family_fraction(m):
        return reduced_fraction(a, b, (m - 1)*cu + cv, (m - 1)*eu + ev)

    assert family_fraction(2)[1].degree() == 5
    minimum = first_violating_length(10)
    m = 1000
    num, den = family_fraction(m)
    degree, length = int(den.degree()), 5*m
    print(json.dumps({
        "violates": degree < length,
        "parameters": f"m={m}, |P|={length}",
        "value": (f"reduced denominator degree={degree}; "
                  f"H_P=({num.as_expr()})/({den.as_expr()}); "
                  f"minimum violating length in Theorem 1.2 scope={minimum}"),
        "construction": (f"Concatenate {m - 1} copies of WBBBW followed by "
                         "one WWBBW and take the cyclic rotation class. B=1, W=0.")
    }))


if __name__ == "__main__":
    main()
