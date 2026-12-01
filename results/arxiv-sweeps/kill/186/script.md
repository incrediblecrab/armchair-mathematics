```python
#!/usr/bin/env python3
import time

DEADLINE = time.monotonic() + 840  # Leave time for final JSON output.
import sys
sys.dont_write_bytecode = True

import json
from fractions import Fraction as Q

MAX_N = 12


class Deadline(Exception):
    pass


def tick():
    if time.monotonic() >= DEADLINE:
        raise Deadline


def require(condition, message):
    if not condition:
        raise ValueError(message)


def search_case(n):
    # Strict reading: I={1} is allowed, but n and s still refer to the
    # entire polynomial. Start with the smallest permitted degree and the
    # smallest proper nonempty subset. A single such I suffices to refute.
    #
    # For f=sum x_i^3 over Q the top gradient cuts out just the origin.
    # J=(f^2,27*x1^6), D_0=(1), D_1=(6*x1). Neither weight ideal is zero.
    #
    # Common log resolution: blow up the origin first. In a chart x_h=t,
    # write f=t^3*b, x1=t*a. The residual ideal is (b^2,a^6).
    # If h=1 then a=1. Otherwise b=1+sum_{i!=h}(x_i/t)^3. On a=b=0
    # some coordinate other than a is nonzero and its partial in b is
    # nonzero. Thus a,b are transverse parameters, independent of t.
    # This center is empty for n=2 and nonempty for every n>=3.
    #
    # Blow up (a,b), then successively (a,b/a) and (a,b/a^2) in the
    # active charts. At step r the active substitution is b=a^r*z.
    # The other chart at each step already has monomial total transforms:
    # there the old residual (z_old^2,a^e), e>=2, becomes (z_old^2).
    # After step 3 both ideals are monomial with normal-crossing support
    # everywhere. Only the following divisors have positive J-order;
    # all components at a given step have the same data.
    best = None
    for r in range(1 if n == 2 else 4):
        tick()
        if r == 0:  # Exceptional divisor over the origin.
            A, vf = n, 3
        else:       # Generic point has t a unit; Jacobian factor a^r.
            A, vf = r + 1, r
        vJ = min(2 * vf, 6)  # v(x1)=1 on every listed divisor.
        for j, vD in ((0, 0), (1, 1)):
            tick()
            score = Q(2 * A + vD, vJ) - Q(j, 6)
            if best is None or score < best[0]:
                best = (score, r, j)
    return best, min(Q(n, 3), Q(2 * n, 6))


# Independent certificate check. Polynomials are sparse dictionaries from
# exponent tuples to integer coefficients; no symbolic resolution catalogue
# or collection of subsets is needed.
def derivative(poly, i):
    result = {}
    for e, c in poly.items():
        tick()
        if e[i]:
            result[e[:i] + (e[i] - 1,) + e[i + 1:]] = e[i] * c
    return result


def value(poly, point):
    total = 0
    for e, c in poly.items():
        tick()
        for x, power in zip(point, e):
            c *= x ** power
        total += c
    return total


def multiply2(p, q):
    result = {}
    for (i, j), c in p.items():
        for (h, k), d in q.items():
            tick()
            e = (i + h, j + k)
            result[e] = result.get(e, 0) + c * d
    return {e: c for e, c in result.items() if c}


def verify(w):
    tick()
    n, j, r = w["n"], w["j"], w["r"]
    require(w["k"] == "Q" and 3 <= n <= MAX_N, "invalid field or chart dimension")
    require(w["I"] == [1] and j in (0, 1), "invalid subset or minor order")
    require(1 <= r <= 3, "invalid blowup chart")

    f = {}
    for c, powers in w["f_terms_coeff_exponents"]:
        tick()
        e = tuple(powers)
        require(len(e) == n and all(type(v) is int and v >= 0 for v in e),
                "invalid exponent vector")
        require(type(c) is int and c != 0 and e not in f, "invalid term")
        f[e] = c
    d = max(map(sum, f))
    require(d >= 3, "degree outside the conjecture")
    top = {e: c for e, c in f.items() if sum(e) == d}

    # Compute the geometric dimension directly: for this certificate each
    # nonzero top partial is a scalar times a pure power. Its radical sets
    # precisely that coordinate to zero, also over the algebraic closure.
    vanishing = set()
    for i in range(n):
        tick()
        g = derivative(top, i)
        if g:
            require(len(g) == 1, "top partial is not a monomial")
            support = [h for h, v in enumerate(next(iter(g))) if v]
            require(len(support) == 1, "top partial is not a pure power")
            vanishing.add(support[0])
    s = n - len(vanishing)

    p = w["point_on_center"]
    require(len(p) == n and p[0] == 0 and value(f, p) == 0, "point off center")
    require(value(derivative(f, 1), p) != 0, "local coordinate Jacobian is zero")
    # Consequently (a=x1,b=f,x3,...,xn) are etale coordinates at p.
    # E dominates the component of a=b=0 through p, not the closed point.
    def in_a(g):
        result = {}
        for e, c in g.items():
            tick()
            require(not any(e[1:]), "generator is not a polynomial in x1 alone")
            result[(e[0], 0)] = c
        return result

    def pull(g):
        for _ in range(r):
            tick()
            # One ordinary blowup chart: (a,z_old)=(a,a*z_new).
            g = {(i + h, h): c for (i, h), c in g.items()}
        return g

    def order(g):
        require(bool(g), "certificate requires a nonzero polynomial")
        return min(e[0] for e in g)  # Order at the generic point of a=0.

    b = {(0, 1): 1}
    partial = derivative(f, 0)
    g = in_a(partial)
    generators = (multiply2(b, b), multiply2(multiply2(g, g), g))
    minor = {(0, 0): 1} if j == 0 else in_a(derivative(partial, 0))
    vJ = min(order(pull(h)) for h in generators)
    require(vJ > 0, "divisor has zero denominator")
    vD = order(pull(minor))

    # All coordinates except b are unchanged, so this derivative is the
    # full Jacobian determinant up to the verified etale unit. Completing
    # the blowups to a common log resolution preserves the generic divisor.
    A = 1 + order(derivative(pull(b), 1))
    upper = Q(2 * A + vD, vJ) - Q(j, 6)
    target = min(Q(n - s, d), Q(2 * (n - s) + d - 3, 3 * (d - 1)))
    require(upper < target, "direct divisor computation does not refute the bound")
    return upper, target, {"d": d, "s": s, "A_E": A, "ord_E_J": vJ, "ord_E_D": vD}


def main():
    last = 1
    verifying = False
    witness = None
    status, note = "none_found", "No strict violation occurred in the completed cases."
    try:
        for n in range(2, MAX_N + 1):
            tick()
            (score, r, j), rhs = search_case(n)
            last = n
            if score >= rhs:
                continue
            verifying = True
            candidate = {
                "k": "Q", "n": n, "I": [1], "j": j,
                "f_terms_coeff_exponents": [
                    [1, [3 if h == i else 0 for h in range(n)]] for i in range(n)
                ],
                "point_on_center": [0, 1, -1] + [0] * (n - 3),
                "r": r,
                "E": "t=0 in x1=t, f=t^r*u, x3,...,xn unchanged, over the center component through the indicated point",
            }
            upper, target, data = verify(candidate)
            require((upper, target) == (score, rhs), "search and direct check disagree")
            candidate.update(data, sigma_upper=str(upper), target=str(target))
            witness, status = candidate, "counterexample"
            note = f"The verified divisor gives sigma_I <= {upper} < {target} for a proper singleton, not the full variable set."
            break
    except Deadline:
        if verifying:
            status, note = "error", "The time limit interrupted direct certificate verification."
        else:
            note = "The time limit was reached without a verified counterexample."
    except Exception as exc:
        status, witness = "error", None
        note = f"Computation failed with {type(exc).__name__}: {exc}."

    checked = ("No cases completed." if last < 2 else
               f"Over Q, f=sum_(i=1)^n x_i^3, I={{1}}, every integer n from 2 through {last} inclusive; both j=0,1 on a common log resolution.")
    print(json.dumps({"status": status, "checked": checked, "witness": witness, "note": note}))


if __name__ == "__main__":
    main()
```
