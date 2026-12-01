```python
# Section 1, notation:
# “Let OK be the ring of integers of a number field K.”
# “where N denotes the norm down to the rational field.”
#
# One generalisation of the second Hardy-Littlewood conjecture to imaginary quadratic
# number fields of class number 1 would be to posit that that the primes in the field are
# more concentrated around the origin. If we write π(ξ, A) for the count of prime elements
# (counting associates with multiplicity) in a disc {η : |N (ξ − η)| ≤ A} centred on the
# algebraic integer ξ, a plausible analgoy would be the conjecture that
#
#                                      ¿   π(0, A) ≥ π(ξ, A)    ¿                        (3)
#
# for all ξ ∈ OK and A such that π(0, A) > 0.
#
# Section 1 identifies the case: “a frustrating omission is the case Q(√−11) where
# we have failed to construct a sufficiently dense admissible set, let alone an instance where
# a shift fully captures all of its primes.”

import json
from math import isqrt

PAPER_STATEMENT = """One generalisation of the second Hardy-Littlewood conjecture to imaginary quadratic
number fields of class number 1 would be to posit that that the primes in the field are
more concentrated around the origin. If we write π(ξ, A) for the count of prime elements
(counting associates with multiplicity) in a disc {η : |N (ξ − η)| ≤ A} centred on the
algebraic integer ξ, a plausible analgoy would be the conjecture that

                                     ¿   π(0, A) ≥ π(ξ, A)    ¿                        (3)

for all ξ ∈ OK and A such that π(0, A) > 0."""


def norm(a, b):
    # (a, b) represents a + bα, with α = (1 + √−11)/2 and α² = α − 3.
    return a * a + a * b + 3 * b * b


def disc_offsets(bound):
    # 4N(a + bα) = (2a + b)² + 11b². Both endpoints are included.
    max_b = isqrt(4 * bound // 11)
    for b in range(-max_b, max_b + 1):
        s = isqrt(4 * bound - 11 * b * b)
        for a in range(-((s + b) // 2), (s - b) // 2 + 1):
            yield a, b


def is_prime_element(a, b):
    n = norm(a, b)
    if n <= 1:
        return False

    # In this class-number-one ring, irreducible elements are prime.
    # Any nontrivial factorization has a factor of norm 2 through floor(√n).
    for c, d in disc_offsets(isqrt(n)):
        m = norm(c, d)
        if m < 2 or n % m:
            continue
        # Multiply by the conjugate of c+dα. The quotient is integral
        # exactly when both resulting coordinates are divisible by m.
        if (a * (c + d) + 3 * b * d) % m == 0 and (b * c - a * d) % m == 0:
            return False
    return True


def prime_count(centre, bound):
    u, v = centre
    return sum(is_prime_element(u + a, v + b) for a, b in disc_offsets(bound))


def main():
    witness = json.loads('{"A": 3, "xi": {"a": 1, "b": 0}, "pi_xi": 5, "pi_0": 4}')
    bound = witness["A"]
    xi = witness["xi"]["a"], witness["xi"]["b"]
    at_zero = prime_count((0, 0), bound)
    at_xi = prime_count(xi, bound)

    reason = (
        f"Counting associates separately gives π(0,{bound})={at_zero} and "
        f"π(ξ,{bound})={at_xi}; the disc centred at 1 includes the inert "
        "prime 2 because N(2 − 1) = 1."
    )
    if (at_zero, at_xi) != (witness["pi_0"], witness["pi_xi"]):
        reason += " The claimed counts differ from the enumeration."

    print(json.dumps({
        "refutes": 0 < at_zero < at_xi,
        "paper_statement": PAPER_STATEMENT,
        "reason": reason,
    }, ensure_ascii=False))


if __name__ == "__main__":
    main()
```
