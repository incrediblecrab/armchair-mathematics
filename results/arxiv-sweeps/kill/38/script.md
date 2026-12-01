```python
import sys
import time

sys.dont_write_bytecode = True
DEADLINE = time.monotonic() + 840

import json
from functools import lru_cache
from math import factorial, prod


def tick():
    if time.monotonic() >= DEADLINE:
        raise TimeoutError("Search time budget reached")


def partitions(weight, rows, cap):
    if weight == 0:
        yield ()
    elif rows:
        for k in range(min(weight, cap), 0, -1):
            for tail in partitions(weight - k, rows - 1, k):
                yield (k,) + tail


def integrated_coefficients(n, r):
    m = symbols(f"m0:{n}")
    vand2 = prod((m[j] - m[i])**2 for j in range(n) for i in range(j))
    h = [Integer(1)] + [Integer(0)] * 8
    for x in m:
        for k in range(1, 9):
            h[k] += x**2 * h[k - 1]

    # Moments divided by the zeroth moment; integration by parts gives
    # M[k+4] = (k+1) M[k]/n for the uncut quartic measure.
    @lru_cache(None)
    def moment(k):
        if k % 2:
            return 0
        if k < 4:
            return 1 if k == 0 else r
        return Rational(k - 3, n) * moment(k - 4)

    @lru_cache(None)
    def raw(lam):
        tick()
        size = len(lam)
        schur = Matrix([
            [h[a-i+j] if a-i+j >= 0 else 0 for j in range(size)]
            for i, a in enumerate(lam)
        ]).det() if size else 1
        return sum(c * prod(moment(k) for k in exps)
                   for exps, c in Poly(vand2 * schur, *m).terms())

    @lru_cache(None)
    def coeff(lam):
        content = prod(Rational(-n, n+j-i)
                       for i, row in enumerate(lam) for j in range(row))
        return cancel(content * raw(lam) / raw(()))

    return coeff


def verify_from_matrix_integral(n, lam, r):
    # Independent extraction from Z(diag(x))/Z(0) by the exact HCIZ angular
    # integral. Put y_i=m_i^2 and b_i=n-1-i. Multiplying tau by det[x_j^b_i]
    # isolates c_lam at the monomial with exponents k_i=b_i+lam_i.
    # In det[exp(-n*x_i*y_j)] this extracts det[y_j^k_i] times the
    # exponential-series factors. No Jacobi-Trudi or content product is used.
    y = symbols(f"y0:{n}")
    base = tuple(range(n - 1, -1, -1))

    def alternant(exps):
        return Poly(Matrix([[v**k for v in y] for k in exps]).det(),
                    *y, domain="ZZ")

    denominator = alternant(base)

    @lru_cache(None)
    def moment(k):
        if k % 2:
            return 0
        q, s = divmod(k, 4)
        return Rational(prod(4*j+s+1 for j in range(q)), n**q) * (r if s else 1)

    @lru_cache(None)
    def radial(exps):
        # For a symmetric polynomial, expanding one of the two Vandermondes
        # and relabeling variables makes all n! permutation terms equal.
        # The remaining Vandermonde integrates to this moment determinant;
        # n! cancels against the empty-partition integral.
        tick()
        return Matrix([[moment(2*exps[i]+i+j) for j in range(n)]
                       for i in range(n)]).det()

    def coeff(p):
        tick()
        k = tuple(b + (p[i] if i < len(p) else 0) for i, b in enumerate(base))
        quotient = alternant(k).exquo(denominator)
        integral = sum(c * radial(exps) for exps, c in quotient.terms())
        scale = (-n)**sum(p) * prod(Rational(factorial(b), factorial(e))
                                    for b, e in zip(base, k))
        return cancel(scale * integral / radial((0,) * n))

    # Every non-hook of weight <= 8 has exactly two diagonal boxes.
    top, bottom = lam[0], lam[1] - 1
    left, right = len(lam) - 1, sum(row >= 2 for row in lam) - 2
    return cancel(coeff(lam)
                  - coeff((top,) + (1,)*left) * coeff((bottom,) + (1,)*right)
                  + coeff((top,) + (1,)*right) * coeff((bottom,) + (1,)*left))


def certified_sign(value, n, r):
    # Strict Cauchy-Schwarz for (1,m^2) and (m,m^3) gives
    # r^2 < M4 = 1/n and M4^2 < M2*M6 = 3*r^2/n.
    # Strictness holds since the density is positive on the whole real line.
    num, den = value.as_numer_denom()
    p = Poly(num * den, r, domain="QQ")  # same sign as value
    if p.is_zero:
        return 0
    terms = [(e[0], c) for e, c in p.terms()]
    if len({k % 2 for k, c in terms}) != 1:
        return None

    # Drop a common positive r if odd; substitute r^2=(lo+hi*u)/(1+u).
    # All admissible moments have u>0, so like-signed coefficients certify
    # strict sign even when the original polynomial vanishes at an endpoint.
    lo, hi = Rational(1, 3*n), Rational(1, n)
    u = Symbol("u")
    d = p.degree() // 2
    q = Poly(sum(c * (lo + hi*u)**(k//2) * (1 + u)**(d-k//2)
                 for k, c in terms), u, domain="QQ")
    if all(c >= 0 for c in q.all_coeffs()):
        return 1
    if all(c <= 0 for c in q.all_coeffs()):
        return -1
    return None


def search(checked):
    r = Symbol("r")
    engines = {}
    inconclusive = 0
    for weight in range(4, 9):
        for n in (2, 3):
            for lam in partitions(weight, n, weight):
                tick()
                diagonal = [i for i, row in enumerate(lam) if row > i]
                if len(diagonal) < 2:
                    continue
                if n not in engines:
                    engines[n] = integrated_coefficients(n, r)
                c = engines[n]
                arms = [lam[i]-1-i for i in diagonal]
                legs = [sum(row > i for row in lam)-1-i for i in diagonal]
                hooks = Matrix([[c((a+1,) + (1,)*b) for b in legs] for a in arms])
                defect = cancel(c(lam) - hooks.det())
                sign = certified_sign(defect, n, r)
                checked.append(f"N={n}, mu={lam}")
                if sign is None:
                    inconclusive += 1
                    continue
                if sign == 0:
                    continue

                direct = verify_from_matrix_integral(n, lam, r)
                if cancel(direct - defect) != 0 or certified_sign(direct, n, r) != sign:
                    raise ArithmeticError("Independent matrix-integral verification disagreed")
                witness = {
                    "N": n, "P(t)": "t^4/4", "mu": list(lam),
                    "times": "p_k=Tr(E^k)", "normalization": "Z(E)/Z(0)",
                    "c_mu_minus_hook_determinant": str(factor(direct)),
                    "r": f"integral_R m^2 exp(-{n}*m^4/4) dm / integral_R exp(-{n}*m^4/4) dm",
                    "strict_bounds_on_r_squared": [str(Rational(1, 3*n)), str(Rational(1, n))],
                }
                direction = "positive" if sign > 0 else "negative"
                return "counterexample", witness, f"The independently integrated defect is strictly {direction}."
    return "none_found", None, f"No defect was certified nonzero; {inconclusive} sign tests were inconclusive."


if __name__ == "__main__":
    checked = []
    try:
        from sympy import Integer, Matrix, Poly, Rational, Symbol, cancel, factor, symbols
        status, witness, note = search(checked)
    except TimeoutError:
        status, witness, note = "none_found", None, "The time budget expired before a counterexample was verified."
    except Exception as exc:
        status, witness, note = "error", None, f"{type(exc).__name__}: {exc}."
    print(json.dumps({
        "status": status,
        "checked": "P(t)=t^4/4; nontrivial Giambelli relations tested: " + ("; ".join(checked) or "none"),
        "witness": witness,
        "note": note,
    }))
```
