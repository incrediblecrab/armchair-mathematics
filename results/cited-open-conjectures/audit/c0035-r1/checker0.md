```python
from collections import Counter
from itertools import combinations_with_replacement
from math import factorial, prod

import sympy as sp


class Undecided(Exception):
    pass


def require(condition, reason):
    if not condition:
        raise Undecided(reason)


def add(a, b):
    return tuple(x + y for x, y in zip(a, b))


def sub(a, b):
    return tuple(x - y for x, y in zip(a, b))


def vand(xs):
    return prod(x - y for i, x in enumerate(xs) for y in xs[i + 1:])


def certify_series(n):
    # Write A(v) = det(x_i^v_j), d = (k-1,...,0), V = A(d).
    # Certify two formal series identities by clearing their denominators.
    xs = sp.symbols(f"x0:{n}")
    z = sp.Symbol("z")
    for k in range(1, n + 1):
        x = xs[:k]
        V = vand(x)
        row = even = 0
        for i, y in enumerate(x):
            rest = x[:i] + x[i + 1:]
            minor = vand(rest)

            # Sum A(d+m*e_1) z^m by expanding the first column.
            # The claimed sum is V / prod_i(1-z*x_i).
            row += (-1)**i * y**(k - 1) * minor * prod(1 - z*v for v in rest)

            # S_k = sum_{a_1>=...>=a_k>=0} A(2a+d). Subtract a_k from
            # every part, sum over a_k, then expand the last column:
            # (1-prod(x)^2) S_k = sum_i sign * prod(rest) * S_{k-1}(rest).
            # Substitute S_j = vand(x) / prod_{i<=l}(1-x_i*x_l) into
            # this recurrence, starting at S_0=1, and clear denominators.
            even += ((-1)**(k - 1 - i) * prod(rest) * minor
                     * prod(1 - y*v for v in x))

        require(sp.expand(row - V) == 0, "one-row alternant identity failed")
        require(sp.expand(even - (1 - prod(x)**2)*V) == 0,
                "even-part alternant identity failed")


def audit():
    r = 4
    N = 2*r
    lam, nu, mu = (5, 5, 5, 5), (11, 10, 8, 6), (15, 10, 10, 10)
    e = [tuple(int(i == j) for j in range(r)) for i in range(r)]
    weights = e + [tuple(-v for v in a) for a in e]

    # Over C, X^T J + J X = 0 iff X = S J for a symmetric matrix S.
    # In these coordinates ad(H) acts by S -> H S + S H^T, so the
    # diagonal Cartan weights on this basis are pairwise sums.
    I, Z = sp.eye(r), sp.zeros(r)
    J = Z.row_join(I).col_join((-I).row_join(Z))
    basis, adj_weights = [], Counter()
    for i, j in combinations_with_replacement(range(N), 2):
        S = sp.zeros(N)
        S[i, j] = S[j, i] = 1
        basis.append(S*J)
        adj_weights[add(weights[i], weights[j])] += 1

    # Tr(ad X ad Y) on Sym^2(C^N) is
    # (N+2) Tr(XY) + Tr(X)Tr(Y); all X=S J are traceless.
    flat = sp.Matrix([list(X) for X in basis])
    trans = sp.Matrix([list(X.T) for X in basis])
    killing_rank = ((N + 2)*flat*trans.T).rank()
    semisimple = killing_rank == len(basis)

    pos = {sub(e[i], e[j]) for i in range(r) for j in range(i + 1, r)}
    pos.update(add(e[i], e[j]) for i, j in combinations_with_replacement(range(r), 2))
    expected = Counter(pos)
    expected.update(tuple(-v for v in a) for a in pos)
    expected[(0,)*r] = r
    simple = [sub(e[i], e[i + 1]) for i in range(r - 1)] + [add(e[-1], e[-1])]
    type_ok = (adj_weights == expected and
               pos - {add(a, b) for a in pos for b in pos} == set(simple))
    print(f"sp_{N}(C): dimension={len(basis)}, Killing rank={killing_rank}, "
          f"semisimple={semisimple}, C4 roots and simple system verified={type_ok}")

    dominant = True
    for name, w in (("lambda (factor)", lam), ("nu (factor)", nu), ("mu (target)", mu)):
        labels = tuple(sp.Rational(2*sum(x*y for x, y in zip(w, a)),
                                   sum(y*y for y in a)) for a in simple)
        ok = all(v.q == 1 and v >= 0 for v in labels)
        print(f"{name}: {w}, coroot pairings={labels}, dominant integral={ok}")
        dominant = dominant and ok
    if not (semisimple and dominant):
        return "DOES-NOT-REFUTE"
    require(type_ok, "root system does not match the specified construction")

    rho = tuple(sp.Rational(sum(a[i] for a in pos), 2) for i in range(r))
    D = sum(lam) + sum(nu) - sum(mu)
    print(f"rho={rho}; total lowering required={D}*t")

    # By the Weyl character formula, multiplying the tensor character by
    # the Weyl denominator and extracting x^(t*mu+rho) picks exactly the
    # requested multiplicity (one strictly dominant exponent per orbit).
    # The expression to extract from is
    # A_C(t*nu+rho) A_C(t*lambda+rho) / (x^rho prod_{a>0}(1-x^-a)),
    # where A_C alternates over signed permutations.
    require(rho == tuple(range(r, 0, -1)) and D >= 0 and
            all(sum(a) >= 0 for a in pos), "unexpected root grading")
    # Each sign flip loses 2*(t*w_i+rho_i) in total exponent, strictly
    # more than D*t. Denominator expansion cannot restore this loss.
    require(all(2*v >= D for w in (lam, nu) for v in w),
            "signed Weyl terms cannot be discarded by total degree")

    # Only ordinary permutation alternants A remain. Since lambda is
    # constant, its alternant cancels the difference-root denominator.
    # Set F(x)=prod_{i<=j}(1-x_i*x_j)^-1 and eta=mu-lambda. We need
    # [x^(t*eta+rho)] A(t*nu+rho) F(x^-1), equivalently
    # [x^(t*nu+rho)] A(t*eta+rho) F(x), by permutation symmetry of F.
    eta = sub(mu, lam)
    s, m = eta[-1], eta[0] - eta[-1]
    require(len(set(lam)) == 1 and eta[1:] == (s,)*(r - 1) and m >= 0,
            "rectangular cancellation or one-row reduction is inapplicable")
    b = sub(nu, (s,)*r)
    require(b == tuple(sorted(b, reverse=True)) and min(b) >= 0 and
            sum(b) - m == D and D % 2 == 0, "unexpected partition degree")
    certify_series(r)

    # After removing the constant shift s*t the target is t*b+rho.
    # Since rho-d is constant, the certified identities rewrite the
    # expression as h_(m*t) * sum_a A(2a+rho), where h_l contains every
    # nonnegative monomial of total degree l exactly once.
    # Thus |a|=D*t/2. For each such partition a its contribution is
    # det[1_{t*b_i+rho_i >= 2*a_j+rho_j}]. The rows are nested suffixes
    # of ones: the determinant is zero unless row i begins at column i,
    # when it is one. As rho decreases by ones this gives precisely the
    # bounds below, which themselves enforce that a is a partition.
    lower = b[1:] + (0,)
    print(f"bounds: t*{lower} <= 2*a <= t*{b}; sum(a)={D//2}*t")

    q, t = sp.symbols("q t")

    def nonnegative_for_all_q(expr):
        p = sp.Poly(expr, q)
        return p.degree() <= 1 and p.nth(0) >= 0 and p.nth(1) >= 0

    negative = False
    for start in (1, 2):  # t = 2*q + start, q >= 0; covers all positive t
        lo = [u*q + (u*start + 1)//2 for u in lower]
        hi = [u*q + (u*start)//2 for u in b]
        widths = [sp.expand(h - l) for h, l in zip(hi, lo)]
        R = sp.expand((D//2)*(2*q + start) - sum(lo))
        require(all(nonnegative_for_all_q(w) and nonnegative_for_all_q(w - R)
                    for w in widths), "a shifted upper bound can bind")
        require(nonnegative_for_all_q(R + 1), "shifted sum can fall below -1")

        # After subtracting lo, unrestricted weak compositions suffice.
        # At R=-1 there are none and the same polynomial product is zero.
        count = prod(R + j for j in range(1, r)) / sp.Integer(factorial(r - 1))
        piece = sp.Poly(count.subs(q, (t - start)/2), t, domain=sp.QQ)
        coeffs = list(reversed(piece.all_coeffs()))
        print(f"t=2*q+{start}, q>=0: shifted sum={R}, widths={widths}")
        print(f"  polynomial in t: {piece.as_expr()}; coefficients low to high: {coeffs}")
        negative = negative or any(c < 0 for c in coeffs)

    # On a common refinement of any two quasi-periods, corresponding
    # polynomials agree at infinitely many integers, hence identically.
    return "REFUTES" if negative else "DOES-NOT-REFUTE"


if __name__ == "__main__":
    try:
        verdict = audit()
    except Undecided as exc:
        print("Reason:", exc)
        verdict = "UNDECIDED"
    print("VERDICT:", verdict)
```
