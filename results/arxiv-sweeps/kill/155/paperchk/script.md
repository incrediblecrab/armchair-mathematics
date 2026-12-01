```python
# §6 (verbatim, retaining the supplied text's notation):
# That is: for λ2 − κ2 = α2 > 0 and |ω| = 1 is there an
# explicitly defined ellipse on which the zeros of Un (z/α) − ωUn (iκ/α) lie?
#
# §1.1: “for real λ, κ ̸= 0 with α2 = λ2 − κ2 ̸= 0”
# §1.1: “For the Chebyshev polynomials Tn and Un they are explicit and lie in (−1, 1) [16, 20].”
# §1.3: “Let f be a real polynomial with real zeros and for a, b, ω ∈ C, a ̸= 0 define the
# operator J (a,b,ω) as
#                             J (a,b,ω) f = f (z/a) − ωf (b/a).”
# Corollary 4.5: “Let fn (λ) = det(A(Pn )−λI) be the characteristic polynomial of the path
# graph on n vertices, and let Fk denote the Fibonacci numbers.”
# Its proof: “It is well known that fn (λ) = Un (−λ/2) [7]. From Un+1 (x) = 2xUn (x) − Un−1 (x)
# one checks by induction that Un (i/2) = in Fn+1 .”

import json
from math import isqrt
from operator import index

import sympy as sp


STATEMENT = (
    "That is: for λ2 − κ2 = α2 > 0 and |ω| = 1 is there an "
    "explicitly defined ellipse on which the zeros of Un (z/α) − ωUn (iκ/α) lie?"
)

WITNESS = json.loads("""{
    "alpha": 2, "kappa": 1, "lambda": {"positive_square_root_of": 5},
    "n": 7, "omega_re_im": [1, 0],
    "zero_disks": {
        "common_denominator": 4722366482869645213696,
        "radius_numerator": 8,
        "center_numerators_re_im": [
            [7722507899705965706779, 2870775554504332211893],
            [1, 4722366482869645213697],
            [9712231036524649759237, -1004012235917711963527],
            [4256196516986101707637, -4227946560021442855207],
            [-7722507899705965706775, 2870775554504332211891],
            [-4256196516986101707637, -4227946560021442855207]
        ]
    }
}""")


def disk_root_count(p, center, r, d):
    # Map the unit disk onto the claimed disk and clear denominators.
    t = sp.Symbol("t")
    x, y = center
    z = (x + sp.I*y + r*t) / d
    q = sp.Poly(d**p.degree() * p.as_expr().subs(p.gens[0], z), t)
    bounds = []
    for c in reversed(q.all_coeffs()):
        a, b = c.as_real_imag()
        s = index(a)**2 + index(b)**2
        lo = isqrt(s)
        bounds.append((lo, lo + (lo*lo != s)))

    # On the unit circle, a strictly dominant c_j t^j certifies exactly
    # j interior roots by Rouché's theorem, and excludes boundary roots.
    total = sum(hi for _, hi in bounds)
    for j, (lo, hi) in enumerate(bounds):
        if lo > total - hi:
            return j
    raise ArithmeticError("No monomial dominates on this disk boundary")


def certify_no_conic(centers, r):
    # Use coordinates (D Re z, D Im z); this invertible scaling preserves conics.
    m = sp.Matrix([[x*x, x*y, y*y, x, y, 1] for x, y in centers])
    # For any points in the disks, their evaluation matrix is m + delta.
    # Each coordinate changes by at most r, so |delta| <= error entrywise.
    error = sp.Matrix([
        [2*abs(x)*r + r*r, (abs(x) + abs(y))*r + r*r,
         2*abs(y)*r + r*r, r, r, 0]
        for x, y in centers
    ])
    bound = error * m.inv().applyfunc(abs)
    # If ||delta m^-1||_infinity < 1, (m + delta)m^-1 is invertible.
    # Thus no nonzero vector of quadratic coefficients vanishes on all six rows.
    if any(sum(bound.row(i)) >= 1 for i in range(bound.rows)):
        raise ArithmeticError("The perturbation bound does not certify invertibility")


def decide(w):
    a, k, n = w["alpha"], w["kappa"], w["n"]
    l2 = w["lambda"]["positive_square_root_of"]
    u, v = w["omega_re_im"]
    if not (l2 > 0 and k != 0 and l2 - k*k == a*a > 0
            and u*u + v*v == 1 and n >= 0):
        return False, "The encoded parameters do not satisfy the hypotheses."

    z = sp.Symbol("z")
    f = sp.chebyshevu(n, z/a)
    # The nonzero factor a**n makes the coefficients Gaussian integers.
    p = sp.Poly(a**n * (f - (u + sp.I*v)*f.subs(z, sp.I*k)), z)
    disks = w["zero_disks"]
    d, r = disks["common_denominator"], disks["radius_numerator"]
    centers = disks["center_numerators_re_im"]
    if d <= 0 or r <= 0 or len(centers) != 6:
        raise ValueError("Expected six disks with positive denominator and radius")
    if any(disk_root_count(p, c, r, d) == 0 for c in centers):
        return False, "A claimed zero disk contains no zero of the paper's translate."

    certify_no_conic(centers, r)
    return True, (
        "The parameters satisfy the hypotheses, and each of the six disks contains "
        "a zero of the translate. Their quadratic evaluation matrix is invertible, "
        "so no ellipse passes through all the zeros."
    )


if __name__ == "__main__":
    refutes, reason = decide(WITNESS)
    print(json.dumps({"refutes": refutes, "paper_statement": STATEMENT,
                      "reason": reason}, ensure_ascii=False))
```
