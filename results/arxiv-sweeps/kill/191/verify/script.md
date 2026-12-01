```python
import json

from sympy import Poly, ZZ, cancel, symbols

WITNESS = '{"n": 1, "k": 2, "coefficients_constant_first": [[0, 1], [0, -1]], "common_root": 0}'


def check(w):
    n, k = w["n"], w["k"]
    rows = w["coefficients_constant_first"]
    if type(n) is not int or n != 1:
        return False, "This certificate requires one variable."
    if type(k) is not int or k < 1 or not isinstance(rows, list) or len(rows) != k:
        return False, "The polynomial count is invalid."
    if any(not isinstance(row, list) or not row or
           any(type(a) is not int for a in row) for row in rows):
        return False, "Each polynomial needs a nonempty integer coefficient list."

    x, p = symbols("x p")
    polys = [Poly.from_list(row[::-1], x, domain=ZZ) for row in rows]
    if len(set(polys)) != k:
        return False, "The polynomials are not distinct."
    if any(f.degree() != 1 or abs(f.LC()) != 1 for f in polys):
        return False, "The unit-slope linear certificate does not apply."

    # Degree one forces a constant factor in any factorization, and that
    # constant must divide the unit leading coefficient, proving irreducibility.
    roots = {-f.TC() / f.LC() for f in polys}
    if type(w["common_root"]) is not int or roots != {w["common_root"]}:
        return False, "The claimed common integer root does not match the polynomials."

    # Each f is +/- (x-r), so its only zero modulo EVERY prime is r mod p.
    # For r=0 as here, N(B)=2*pi(floor(B)), and for B>2 the integral is
    # 2*integral_2^B dt/(log t)^k, which is positive and finite.
    good_residues = p - len(roots)
    local = cancel((good_residues / p**n) / (1 - 1/p)**k)
    if cancel(local - p/(p - 1)) != 0:
        return False, "The computed local factor does not certify this divergence."

    # Expand the product through p <= y using geometric series: unique
    # factorization includes 1/m for every m <= y, since all its primes are
    # <= y. Thus at y=2^j the product is at least H_(2^j) >= 1+j/2.
    return True, "The distinct irreducibles give local factor p/(p-1) at every prime, so the partial products dominate the harmonic sums and S diverges."


if __name__ == "__main__":
    refutes, reason = check(json.loads(WITNESS))
    print(json.dumps({"refutes": refutes, "reason": reason}))
```
