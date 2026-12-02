import json
from sympy import Poly, Symbol, ZZ

x = Symbol("x")


def poly(coeffs):
    return Poly.from_list(coeffs[::-1], x, domain=ZZ)


one, z = poly([1]), poly([0, 1])


def local_counts(s, preceding):
    # At a recurrent root of length-M necklace, original row i has
    # height M-u_i, where u_i=i-b_i. After t moves its height is M-u_i+t
    # if unused. The new partition length is the height just played.
    # Thus the next key must be <= previous_key+2, initially with
    # previous_key=-b_0 because the root has M-1+b_0 positive rows.
    #
    # For depth d take M>2d+2: played heights start at >=M-2 and drop
    # by at most one per move, whereas newly created rows have height
    # at most d. Hence original keys give the exact limiting walk counts.
    keys = tuple(i - int(b == "B") for i, b in enumerate(s, 1))
    q = keys[-1]
    a = [0] * (len(s) + 1)
    b = a.copy()

    def visit(left, prev):
        depth = len(s) - len(left)
        if depth:
            a[depth] += 1
            if not left or left[-1] < q:
                b[depth] += 1
        for j, u in enumerate(left):
            if u > prev + 2:
                break
            if j and left[j - 1] == u:
                continue  # Equal heights give the same reverse move.
            visit(left[:j] + left[j + 1:], u)

    visit(keys, -int(preceding == "B"))
    return poly(a), poly(b)


def block(word):
    # At BB|W the last key q is unique and the first right key is q+2.
    # A crossing must immediately follow q. After returning left, the
    # walk cannot cross again. Excising the right subwalk leaves exactly
    # a local walk using q; conversely any nonempty right walk can be
    # inserted just after q in any such local walk.
    #
    # Hence a suffix has nonempty-walk series a+b*f, with f the
    # nonempty-walk series starting immediately right of the cut.
    assert word.startswith("W") and word.endswith("BB")
    pairs = [local_counts(word[i:], word[i - 1]) for i in range(len(word))]
    a, b = pairs[0]
    return a, b, sum(v for v, _ in pairs), sum(w for _, w in pairs)


def join(left, right):
    # A+B*f counts from the first position; C+D*f sums over all starts.
    a, b, c, d = left
    e, f, g, h = right
    return a + b*e, b*f, c + d*e + g, d*f + h


def main():
    h = 4
    n = 2**h
    U, V = "WBB", "WWBB"
    P = (U + V)*n + (V + U)*n
    assert P not in (P + P)[1:-1]  # No nonidentity rotation fixes P.

    u, v = block(U), block(V)
    X, Y = join(u, v), join(v, u)
    T = X[1]
    assert T == Y[1] and T.degree() == 7

    # In the cyclic equation for the first start, the inhomogeneous
    # term is (1+T+...+T^(n-1))*(A_X+T^n*A_Y). Cancel that geometric
    # factor against 1-T^(2n), giving f=F/Q.
    F = X[0] + T**n * Y[0]
    Q = (one - T) * (one + T**n)
    for _ in range(h):
        X, Y = join(X, X), join(Y, Y)
    A, B, C, D = join(X, Y)
    assert A*Q == (one - B)*F

    # A depth-d reverse walk from the set of roots counts each partition
    # of level <=d exactly once: its forward d-step walk is unique.
    # Thus (1-x) converts walk counts into exact level counts.
    N = (one - z) * ((C + len(P))*Q + D*F)
    g = Q.gcd(N)
    if g.eval(0) < 0:
        g = -g
    degree = int(Q.exquo(g).degree())
    print(json.dumps({
        "violates": degree != len(P),
        "parameters": f"n={n}, |P|={len(P)}",
        "value": (f"reduced denominator degree={degree}; "
                  f"denominator=(1-T)*(1+T**{n})/({g.as_expr()}), "
                  f"T={T.as_expr()}"),
        "construction": f"U={U}, V={V}; P=(UV)^{n}(VU)^{n}, read cyclically"
    }))


if __name__ == "__main__":
    main()
