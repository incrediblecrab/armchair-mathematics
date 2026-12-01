```python
import time

START = time.monotonic()
SEARCH_END = START + 860
VERIFY_END = START + 890

import json
from functools import lru_cache
from itertools import product
from math import isqrt


class SearchDeadline(Exception):
    pass


def search_tick():
    if time.monotonic() >= SEARCH_END:
        raise SearchDeadline


def verify_tick():
    if time.monotonic() >= VERIFY_END:
        raise RuntimeError("independent verification reached its deadline")


def divide_monic(f, g):
    """Exact division of integer polynomials, constant coefficient first."""
    r = f[:]
    q = [0] * (len(f) - len(g) + 1)
    for i in range(len(q) - 1, -1, -1):
        search_tick()
        c = r[i + len(g) - 1]
        q[i] = c
        for j, v in enumerate(g):
            r[i + j] -= c * v
    if any(r):
        raise ArithmeticError("nonzero remainder in cyclotomic construction")
    return q


def encoded_roots(k, ell):
    polys = {}
    for d in range(1, k + 1):
        search_tick()
        if k % d:
            continue
        f = [-1] + [0] * (d - 1) + [1]
        for e, g in polys.items():
            if d % e == 0:
                f = divide_monic(f, g)
        polys[d] = f

    phi = polys[k]
    degree = len(phi) - 1
    row = (1,) + (0,) * (degree - 1)
    rows = []
    for _ in range(k):
        search_tick()
        rows.append(row)
        row = tuple((row[i - 1] if i else 0) - row[-1] * phi[i]
                    for i in range(degree))

    # Each row represents X^t modulo Phi_k. Only ADDITIVE operations on
    # their encodings are used. Every tested difference has at most
    # 4*ell+2 signed root terms, counting multiplicity. Its coefficients
    # thus have absolute value < base. Evaluation at base can vanish only
    # if every coefficient vanishes (reduce modulo base, then iterate).
    height = max(abs(c) for row in rows for c in row)
    base = (4 * ell + 2) * height + 1
    return tuple(sum(c * base**i for i, c in enumerate(row)) for row in rows)


def verify(k, ell, a, b):
    """Independent check using group-ring coefficients and exact Fourier traces."""
    verify_tick()
    if (type(k) is not int or k < 4
            or not any(k % d == 0 for d in range(2, isqrt(k) + 1))):
        raise ValueError("witness arity is not composite and at least four")
    if type(ell) is not int or ell < 2 or len(a) != ell or len(b) != ell:
        raise ValueError("invalid witness length")
    if any(type(x) is not int or not 0 <= x < k for w in (a, b) for x in w):
        raise ValueError("invalid witness exponent")

    # Work at xi = exp(pi*i/k), independently of the search representation.
    m = 2 * k
    traces = {}
    for d in range(1, m + 1):
        verify_tick()
        if m % d:
            continue
        proper = [e for e in traces if d % e == 0]
        # Sum the h-th powers of all d-th roots, then remove smaller orders.
        traces[d] = tuple((d if h % d == 0 else 0)
                          - sum(traces[e][h] for e in proper) for h in range(m))
    c = traces[m]

    def is_zero(p):
        # The probes are the Fourier transform of the evaluations P(xi^s)
        # at primitive exponents s, extended by zero at other exponents.
        # All probes vanish iff all those evaluations vanish; for integer
        # P these evaluations are conjugates, so testing this is exact.
        for t in range(m):
            verify_tick()
            if sum(v * c[(j - t) % m] for j, v in enumerate(p)):
                return False
        return True

    for s in range(1, ell):
        verify_tick()
        p = [0] * m
        p[0] = 2
        for w in (a, b):
            for j in range(ell):
                p[(2 * (w[j] - w[(j + s) % ell])) % m] += 1
        if not is_zero(p):
            raise ArithmeticError(f"independent lag check failed at shift {s}")

    allowed = range(0, m, 2) if k % 2 == 0 else range(m)

    def is_twice_allowed_root(p):
        for r in allowed:
            verify_tick()
            p[r] -= 2
            equal = is_zero(p)
            p[r] += 2
            if equal:
                return True
        return False

    def rotated_sum(w, phase):
        p = [0] * m
        for x in w:
            p[2 * ((x + phase) % k)] += 1
        return p

    for h in range(k):
        verify_tick()
        alpha = rotated_sum(a, h)
        for g in range(k):
            verify_tick()
            beta = rotated_sum(b, g)
            u2 = [alpha[j] - alpha[-j] - beta[j] - beta[-j] for j in range(m)]
            v2 = [beta[j] - beta[-j] - alpha[j] - alpha[-j] for j in range(m)]
            if k % 2:
                # Literal condition: u and v/xi must belong to R_(2k).
                v2 = v2[1:] + v2[:1]
            if is_twice_allowed_root(u2) and is_twice_allowed_root(v2):
                raise ArithmeticError(f"independent check found phases ({h},{g})")


class Coverage:
    def __init__(self):
        self.done = []
        self.active = None

    def block(self, k, ell, lo, hi):
        self.active = (k, ell)
        self.lo, self.hi = lo, hi
        self.b_done = 0
        self.a_end = lo

    def describe(self):
        full = ", ".join(map(str, self.done)) or "none"
        text = ("i,j are zero-based lexicographic ranks of the A,B exponent tails "
                "with both first exponents fixed to 0; each rank ranges from 0 "
                "through k^(ell-1)-1. All rank pairs for (k,ell): " + full + ".")
        if self.active is not None:
            text += (f" For {self.active} the additional screened rank pairs are "
                     f"i<{self.lo} (any j), or {self.lo}<=i<{self.hi} and "
                     f"j<{self.b_done}, or {self.lo}<=i<{self.a_end} and "
                     f"j={self.b_done}.")
        return text


def search_case(k, ell, coverage):
    z = encoded_roots(k, ell)
    target = {2 * x for x in z}
    if k % 2:
        # Strict reading: u in R_(2k) and v/exp(pi*i/k) in R_(2k).
        # Division by a group member preserves membership, and for odd k
        # R_(2k) is precisely R_k union -R_k. No coset condition is added.
        target.update(-2 * x for x in z)

    # The omitted lags are conjugates of included lags, and -2 is real.
    lags = [tuple((j, (j + s) % ell) for j in range(ell))
            for s in range(1, ell // 2 + 1)]

    def signature(w):
        return tuple(sum(z[(w[i] - w[j]) % k] for i, j in lag) for lag in lags)

    @lru_cache(maxsize=512)
    def phase_parts(sorted_word):
        parts = []
        for h in range(k):
            search_tick()
            s = sum(z[(x + h) % k] for x in sorted_word)
            sc = sum(z[(-x - h) % k] for x in sorted_word)
            parts.append((s + sc, s - sc))
        return tuple(parts)

    def normalizable(a, b):
        # Sorting is only for entry sums, never for autocorrelations.
        ap = phase_parts(tuple(sorted(a)))
        bp = phase_parts(tuple(sorted(b)))
        for ar, ai in ap:
            search_tick()
            for br, bi in bp:
                search_tick()
                if ai - br in target and bi - ar in target:
                    return True
        return False

    # Independent first-entry normalization preserves autocorrelations and
    # merely reindexes the subsequent independent phase choices.
    size = k ** (ell - 1)
    width = min(2048, (size + 1) // 2)
    a_tails = product(range(k), repeat=ell - 1)
    for lo in range(0, size, width):
        search_tick()
        hi = min(lo + width, size)
        coverage.block(k, ell, lo, hi)
        needed = {}
        for i in range(lo, hi):
            search_tick()
            a = (0,) + next(a_tails)
            key = tuple(-2 * z[0] - x for x in signature(a))
            needed.setdefault(key, []).append((i, a))

        for j, tail in enumerate(product(range(k), repeat=ell - 1)):
            search_tick()
            b = (0,) + tail
            for i, a in needed.get(signature(b), ()):
                # Bucket order is increasing i; intervening ranks failed a lag.
                coverage.a_end = i
                search_tick()
                if not normalizable(a, b):
                    verify(k, ell, a, b)
                    coverage.a_end = i + 1
                    return {"k": k, "ell": ell,
                            "A_exponents": list(a), "B_exponents": list(b)}
                coverage.a_end = i + 1
            coverage.b_done = j + 1
            coverage.a_end = lo
    return None


def main():
    coverage = Coverage()
    status, witness = "none_found", None
    note = "Every Legendre pair in the searched range admits a normalization."
    try:
        # No search range was reported for these composites. Order the grid
        # by increasing normalized word count (equivalently, rank-pair count).
        cases = sorted((k ** (ell - 1), ell, k)
                       for k in (6, 8, 9, 10, 12, 14, 15) for ell in range(2, 6))
        for _, ell, k in cases:
            search_tick()
            witness = search_case(k, ell, coverage)
            if witness is not None:
                status = "counterexample"
                note = ("Exponent t denotes exp(2*pi*i*t/k), and independent "
                        "verification confirmed all lags and excluded all k^2 phases.")
                break
            coverage.done.append((k, ell))
            coverage.active = None
    except SearchDeadline:
        note = "The search deadline was reached without a counterexample in the screened range."
    except Exception as exc:
        status, witness = "error", None
        note = f"The computation stopped with {type(exc).__name__}: {exc}."
    print(json.dumps({"status": status, "checked": coverage.describe(),
                      "witness": witness, "note": note}))


if __name__ == "__main__":
    main()
```
