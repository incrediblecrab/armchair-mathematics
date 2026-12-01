import json
from functools import lru_cache
from itertools import product

from sympy import Poly, ZZ, symbols

x = symbols("x")
X = Poly(x, x, domain=ZZ)
ONE = Poly(1, x, domain=ZZ)


def poly(coeffs):
    return Poly.from_list(list(reversed(coeffs)), x, domain=ZZ)


def safe_cut(w):
    # B|W gives a gap of two; at least one endpoint must have one copy.
    return w[-1] == 1 and w[0] == 0 and (w[-2] == 1 or w[1] == 0)


def block(w):
    assert safe_cut(w)
    sites = tuple(i - b for i, b in enumerate(w))
    z = sites[-1]

    # At a recurrent root of necklace length M starting at bead j, row i
    # has size M-1+j-(i-b_i), and the row count is M-1+b_{j-1}.
    # Thus the initial bound is s_i <= s_{j-1}+2. A reverse move makes
    # the played size the new row count and adds one to every survivor,
    # giving the same bound with the last played site in place of s_{j-1}.
    # At fixed depth d, sites advance by at most 2d. Newly created rows
    # have size at most d, so cannot be played as M tends to infinity.

    @lru_cache(None)
    def count(rem, last):
        # f: words confined to this block.
        # e: pairs (word before exit, word after return), omitting the
        # nonempty intervening word to the right. Either segment may be empty.
        f = [1] + [0] * len(rem)
        e = [0] * len(f)
        for i, t in enumerate(rem):
            if t > last + 2:
                break
            if i and t == rem[i - 1]:
                continue  # Equal-sized rows give the same predecessor.
            u, v = count(rem[:i] + rem[i + 1:], t)
            for d, (a, b) in enumerate(zip(u, v), 1):
                f[d] += a
                e[d] += b

        if last == z:
            # Crossing right requires z -> z+2. After returning left,
            # recrossing is impossible: a singleton endpoint was consumed.
            # The first move on return is unrestricted, just as in f at z.
            e = [a + b for a, b in zip(e, f)]
        return tuple(f), tuple(e)

    f0, e0 = count(sites, -2)
    U = [0] * (len(w) + 1)
    V = [0] * len(U)
    for j in range(len(w)):
        f, e = count(sites[j:], sites[j - 1] if j else -2)
        for d, (a, b) in enumerate(zip(f, e)):
            U[d] += a
            V[d] += b

    # Nonempty words from a boundary satisfy D_i = A_i + T_i D_{i+1}.
    # All starts inside block i, including empty words, give U_i + V_i D_{i+1}.
    return poly(f0) - ONE, poly(e0), poly(U), poly(V)


def fraction(A, T, U, V):
    # With common boundary statistics A,T, the unique formal series is
    # D=A/(1-T), since T(0)=0. U,V here are summed over a whole period.
    q = ONE - T
    # Reverse words starting with the cycle predecessor contribute x times
    # the full forest. Removing them counts each state at its first-hit level.
    n = (ONE - X) * (U * q + V * A)
    g = n.gcd(q)
    n, q = n.exquo(g), q.exquo(g)
    return (-n, -q) if q.eval(0) < 0 else (n, q)


def least_violating_length(upper):
    # Exact minimality check, not used to select the family. Every primitive
    # period of length >=3 has a run of length >=2, hence a safe B|W cut.
    # Taking its entire period as one block makes the same fraction exact.
    for p in range(3, upper):
        for w in product((0, 1), repeat=p):
            if not safe_cut(w):
                continue
            rotations = {w[i:] + w[:i] for i in range(p)}
            if len(rotations) != p or w != min(filter(safe_cut, rotations)):
                continue
            if fraction(*block(w))[1].degree() != p:
                return p
    return upper


def main():
    m = 1_000_000
    A, T, U, V = block((0, 0, 1, 1, 1))
    a, t, u, v = block((0, 0, 0, 1, 1))
    assert (A, T) == (a, t)
    assert T == 2 * X**3 + 6 * X**4 + 9 * X**5

    # T(1)>1 gives a root of 1-T in (0,1). At that root A and the
    # total V are positive, so the irreducible denominator survives.
    assert (ONE - T).is_irreducible and T.eval(1) > 1
    assert fraction(A, T, U + u, V + v)[1].degree() == 5  # m=2
    n, q = fraction(A, T, (m - 1) * U + u, (m - 1) * V + v)
    degree = int(q.degree())
    least = least_violating_length(10)
    print(json.dumps({
        "violates": degree != 5 * m,
        "parameters": f"m={m}; |P|={5*m}",
        "value": (f"reduced denominator degree={degree}; "
                  f"H_P=({n.as_expr()})/({q.as_expr()}); "
                  f"globally smallest violating length={least}"),
        "construction": f"Concatenate {m-1} copies of WWBBB and one WWWBB; take cyclic rotations."
    }))


if __name__ == "__main__":
    main()
