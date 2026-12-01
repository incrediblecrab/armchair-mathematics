```python
import json
import time
from fractions import Fraction

DEADLINE = time.monotonic() + 840
MAX_DEGREE = 12


def tick():
    if time.monotonic() >= DEADLINE:
        raise TimeoutError


def cases():
    # No multiplicity checks were reported. Start with q=2, smallest total
    # degree first, then smallest dimension; omit variable-renaming duplicates.
    for d in range(1, MAX_DEGREE + 1):
        tick()
        yield (d,)
        for a in range(1, d // 2 + 1):
            tick()
            yield (a, d - a)


def screen(A):
    # f = product x_i^a_i over Q_2. With z=2^n*t, the valuation
    # generating function is G(z)=product 1/(2-z^a_i), by independence
    # and Pr(v_2(x)=j)=2^(-j-1). Summing tails for m>=1 gives
    # F(t)=z*(1-G(z))/(1-z). The apparent pole at z=1 is removable.
    #
    # At every complex solution of z^k=2, k in A, the pole order is
    # A.count(k): distinct k have distinct radii, and G has numerator 1.
    # These are all poles. Using ordinary complex absolute value gives
    # log_2|alpha|-n = -1/k without evaluating a logarithm.
    #
    # The monomial b-polynomial has factors s+j/a for a in A, 1<=j<=a.
    # Strict reading: the multiplicity must be in [1,e], not at least e.
    hit = None
    for k in sorted(set(A)):  # At most two distinct radii.
        tick()
        e = A.count(k)
        multiplicity = sum(a % k == 0 for a in A)
        if not 1 <= multiplicity <= e and hit is None:
            hit = (k, e, multiplicity)
    return hit


# Dense univariate polynomials, constant coefficient first. All polynomial
# arrays below have length at most 2*MAX_DEGREE+1.
def add(*polys):
    out = [0] * max(map(len, polys))
    for p in polys:
        tick()
        for i, v in enumerate(p):
            tick()
            out[i] += v
    return out


def mul(p, q):
    out = [0] * (len(p) + len(q) - 1)
    for i, u in enumerate(p):
        tick()
        for j, v in enumerate(q):
            tick()
            out[i + j] += u * v
    return out


def factor_order(poly, k, c):
    """Multiplicity of X^k-c by exact monic long division."""
    r = poly[:]
    while r and r[-1] == 0:
        tick()
        r.pop()
    if not r:
        raise ArithmeticError("Cannot take the factor order of the zero polynomial")
    order = 0
    while len(r) > k:
        tick()
        q = [0] * (len(r) - k)
        for i in range(len(q) - 1, -1, -1):
            tick()
            q[i] = r[i + k]
            r[i] += c * q[i]
        if any(r[:k]):
            break
        order += 1
        r = q
    return order


def tails_from_residues(A):
    # Independent pole verification from the defining congruence counts.
    # H_A(m) is the fraction of residue tuples solving f=0 mod 2^m,
    # extended by 1 for m<=0. Write H_A(z)=sum_{m>=1} H_A(m) z^m.
    # Then F(t)=H_A(2^n*t).
    #
    # Split tuples by parity. An odd coordinate contributes a unit; an
    # even coordinate of exponent a can be halved, reducing m by a.
    # The reduced threshold is <=m-1, so halving leaves enough digits.
    # With S_j=z+...+z^j, the one-variable recurrence sums to
    # (2-z^a)H_a=S_a. For two variables the four parity classes give
    # (4-z^(a+b))H_ab=S_a+z^a H_a+S_b+z^b H_b+S_(a+b).
    def S(j):
        return [0] + [1] * j

    def denominator(c, j):
        return [c] + [0] * (j - 1) + [-1]

    a = A[0]
    sa, da = S(a), denominator(2, a)
    if len(A) == 1:
        return sa, da

    b = A[1]
    sb, db = S(b), denominator(2, b)
    common = mul(da, db)
    num = add(mul(add(sa, sb, S(a + b)), common),
              [0] * a + mul(sa, db),
              [0] * b + mul(sb, da))
    return num, mul(denominator(4, a + b), common)


def minimal_b_from_derivatives(A):
    # Apply product_i d_i^a_i to f^(s+1). Differentiating a coordinate
    # currently of exponent a*s+h multiplies its coefficient by a*s+h.
    coeff = [1]
    for a in A:
        tick()
        for h in range(a, 0, -1):
            tick()
            coeff = mul(coeff, [h, a])

    # Minimality from the defining operator identity: in normal order,
    # a term c(s)*x^u*d^v can contribute to the coefficient of f^s only
    # if v_i=a_i+u_i for every i. Its derivative coefficient therefore
    # contains every factor just computed, with repetitions. Their product
    # divides any possible b(s), and the operator above attains it up to
    # its nonzero leading scalar.
    return [Fraction(v, coeff[-1]) for v in coeff]


def verify(A, k, predicted_e, predicted_mult):
    tick()
    if (len(A) not in (1, 2) or any(type(a) is not int or a < 1 for a in A)
            or not 1 <= k <= sum(A)):
        raise ValueError("Candidate is outside the verification domain")

    num, den = tails_from_residues(A)
    # X^k-2 is irreducible by Eisenstein at 2 and is separable. Hence
    # its net denominator order is the order at its positive real root,
    # even if the fraction from the residue recurrence is not reduced.
    e = factor_order(den, k, 2) - factor_order(num, k, 2)
    if e <= 0:
        raise ArithmeticError("The residue counts do not give the claimed pole")

    n = len(A)
    pole_power = Fraction(2, 2 ** (n * k))  # t^k at the positive pole
    root = Fraction(n * k - 1, k) - n      # alpha^k = 2^(n*k-1)
    b = minimal_b_from_derivatives(A)
    mult = factor_order(b, 1, root)
    if (e, mult) != (predicted_e, predicted_mult) or 1 <= mult <= e:
        raise ArithmeticError("Direct verification did not confirm the refutation")

    return {
        "L": "Q_2", "p": 2, "q": 2, "n": n,
        "f": {"coefficient": 1, "monomial_exponents": list(A)},
        "alpha_inverse": (str(pole_power) if k == 1 else
                          f"positive real solution of t^{k}={pole_power}"),
        "e_alpha": e,
        "log_q_abs_alpha_minus_n": str(root),
        "b_f_coefficients_ascending": [str(v) for v in b],
        "root_multiplicity": mult,
    }


def main():
    checked = 0
    status, witness = "none_found", None
    note = "The finite search completed without a counterexample."
    try:
        for A in cases():
            tick()
            hit = screen(A)
            checked += 1
            if hit is not None:
                witness = verify(A, *hit)
                status = "counterexample"
                note = (f"At s={witness['log_q_abs_alpha_minus_n']}, multiplicity "
                        f"{witness['root_multiplicity']} is outside the required "
                        f"interval [1,{witness['e_alpha']}].")
                break
    except TimeoutError:
        status, witness = "none_found", None
        note = "The time limit was reached before a counterexample was verified."
    except (ArithmeticError, ValueError) as exc:
        status, witness = "error", None
        note = f"{type(exc).__name__}: {exc}."

    coverage = (f"All complex poles for the first {checked} cases of this ordered "
                f"list over Q_2: for d=1 through {MAX_DEGREE} increasing, x^d "
                "(n=1), then x^a*y^(d-a) (n=2) for a=1 through floor(d/2) increasing.")
    print(json.dumps({"status": status, "checked": coverage, "witness": witness,
                      "note": note}, separators=(",", ":")))


if __name__ == "__main__":
    main()
```
