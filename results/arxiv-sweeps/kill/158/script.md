```python
import time

START = time.monotonic()
SEARCH_END = START + 870
VERIFY_END = START + 885

import json
from fractions import Fraction
from itertools import permutations, product
from math import comb, gcd


def tick(end=SEARCH_END):
    if time.monotonic() >= end:
        raise TimeoutError


def lcm(a, b):
    return a // gcd(a, b) * b


# The paper gives no numerical search range. The binary box already includes
# cases outside both stated sufficient conditions; the next shell allows 3.
# One example over Q suffices, but a negative result is only about this search.
# Strict reading: use ALL associated primes, and equality is not a violation.
def support_systems(n, e, m):
    def walk(prefix, start):
        if len(prefix) == m:
            # Stream permutations; keep one support system per variable orbit.
            for p in permutations(range(n)):
                tick()
                image = tuple(sorted(
                    sum(1 << p[j] for j in range(n) if s & (1 << j))
                    for s in prefix
                ))
                if image < prefix:
                    return
            yield prefix
            return
        for s in range(start, 1 << n):
            tick()
            if bin(s).count("1") == e:
                yield from walk(prefix + (s,), s + 1)

    yield from walk((), 1)


def initial_degree(n, rows):
    # Taking one cheapest pure power per row and forming their lcm gives
    # a feasible monomial of degree at most this initial upper bound.
    best = sum(min(w for _, w in row) for row in rows)
    a = [0] * n

    def visit(i, degree):
        nonlocal best
        tick()
        if degree >= best:
            return
        if i == len(rows):
            best = degree
            return
        row = rows[i]
        if any(a[j] >= w for j, w in row):
            visit(i + 1, degree)
            return
        # Every feasible extension must make at least one of these raises.
        for j, w in row:
            old = a[j]
            a[j] = w
            visit(i + 1, degree + w - old)
            a[j] = old

    visit(0, 0)
    return best


def violating_point(n, e, rows, A):
    # At P_i all other components become units. Membership of x^a in
    # Q_i^r there requires and suffices that sum_j floor(a_j/w_ij) >= r.
    # Hence a/r is LP-feasible, and conversely every rational feasible u
    # gives a symbolic monomial by clearing the denominators of u and u_j/w_ij.
    m = len(rows)
    target = A + e - 1
    factor = e + 1
    if A <= 2:  # Every row forces sum(u) >= 1.
        return None

    D = 6  # All searched weights divide 6.
    cols = [[0] * m for _ in range(n)]
    for i, row in enumerate(rows):
        if factor * min(w for _, w in row) >= target:
            return None
        for j, w in row:
            cols[j][i] = D // w
    # Add all covering inequalities to get another cheap exact lower bound.
    if factor * D * m >= target * max(map(sum, cols)):
        return None

    # Solve the packing dual: maximize sum(y), y >= 0, (cols/D)y <= 1.
    # The slack basis starts feasible. Any feasible dual objective reaching
    # the threshold rules out a violation, even before optimality.
    t = [
        [Fraction(x, D) for x in col]
        + [Fraction(int(j == k)) for k in range(n)] + [Fraction(1)]
        for j, col in enumerate(cols)
    ]
    t.append([Fraction(-1)] * m + [Fraction(0)] * (n + 1))
    basis = list(range(m, m + n))
    while True:
        tick()
        obj = t[-1]
        if factor * obj[-1] >= target:
            return None
        k = next((h for h in range(m + n) if obj[h] < 0), None)
        if k is None:
            # At optimality the objective coefficients on the original slack
            # columns are the nonnegative optimal covering multipliers u.
            return tuple(obj[m:m + n])
        # Bland's entering and leaving rules handle degenerate vertices.
        i = min((j for j in range(n) if t[j][k] > 0),
                key=lambda j: (t[j][-1] / t[j][k], basis[j]), default=None)
        if i is None:
            raise ArithmeticError("unexpected unbounded packing dual")
        pivot = [v / t[i][k] for v in t[i]]
        for j, row in enumerate(t):
            if j != i and row[k]:
                h = row[k]
                t[j] = [x - h * y for x, y in zip(row, pivot)]
        t[i] = pivot
        basis[i] = k


def verify(c, B):
    # Rebuild from the proposed output, without calling either search solver.
    def require(ok, message):
        if not ok:
            raise ArithmeticError(message)

    tick(VERIFY_END)
    n, e, A = c["n"], c["e"], c["A"]
    E, W = c["supports"], c["weights"]
    require(c["field"] == "Q" and n in (4, 5) and 3 <= e <= min(4, n - 1),
            "invalid field or dimensions")
    require(len(E) == len(W) and len(E) in (3, 4), "invalid component count")
    blocks = []
    for edge, weights in zip(E, W):
        require(len(edge) == len(set(edge)) == len(weights) == e,
                "invalid component size")
        require(all(type(j) is int and 1 <= j <= n for j in edge)
                and all(type(w) is int and 1 <= w <= B for w in weights),
                "invalid variable or weight")
        blocks.append(dict(zip((j - 1 for j in edge), weights)))
    require(len({frozenset(q) for q in blocks}) == len(blocks),
            "repeated component support")
    largest = max(max(q.values()) for q in blocks)
    require(B == 2 or largest == B, "candidate outside weight shell")

    def hits(a, q):
        return any(a[j] >= w for j, w in q.items())

    def in_I(a):
        return all(hits(a, q) for q in blocks)

    require(not in_I([0] * n) and in_I([largest] * n), "zero or unit ideal")
    require(type(A) is int and 1 <= A <= n * largest, "invalid initial degree")
    attained = False
    # Every monomial of total degree <= A occurs here, without truncating
    # coordinates at generator weights or using the search's branching rule.
    for a in product(range(A + 1), repeat=n):
        tick(VERIFY_END)
        d = sum(a)
        if d <= A and in_I(a):
            require(d == A, "smaller monomial belongs to the ideal")
            attained = True
    require(attained, "initial degree not attained")

    u = tuple(Fraction(x) for x in c["u"])
    require(len(u) == n and min(u) >= 0, "invalid rational point")
    r = 1
    for x in u:
        r = lcm(r, x.denominator)
    for q in blocks:
        require(sum(u[j] / w for j, w in q.items()) >= 1, "infeasible point")
        for j, w in q.items():
            r = lcm(r, (u[j] / w).denominator)
    a = [x.numerator * (r // x.denominator) for x in u]

    # Each pure-power component Q_i is P_i-primary. For arbitrary polynomial
    # f, if (I:f) is prime, the intersection of the (Q_i:f) equals that prime.
    # Their product lies in the intersection, so one factor equals the prime.
    # Any proper (Q_i:f) has radical P_i. Thus no other primes can occur.
    for i, q in enumerate(blocks):
        tick(VERIFY_END)
        # Conversely, exhibit (I:x^f) = P_i: f misses only Q_i, by one
        # in each support coordinate. No multiplier outside those variables
        # can remedy the miss using only variables outside the support.
        f = [q[j] - 1 if j in q else largest for j in range(n)]
        require(all(hits(f, h) == (k != i) for k, h in enumerate(blocks)),
                "failed associated-prime certificate")
        for j in q:
            f[j] += 1
            require(in_I(f), "failed colon generator")
            f[j] -= 1

        # Direct localization certificate, not an LP optimality check:
        # construct a product of r actual monomials of I (with multiplicities).
        # It must divide x^a after multiplying by a monomial outside P_i.
        remaining = r
        total = [0] * n
        for j, w in q.items():
            count = min(remaining, a[j] // w)
            if count:
                b = [0 if k in q else largest for k in range(n)]
                b[j] = w
                require(in_I(b), "ordinary-power factor is not in the ideal")
                for k in range(n):
                    total[k] += count * b[k]
                remaining -= count
        require(remaining == 0, "too few ordinary-power factors")
        clearing = [max(0, h - x) for h, x in zip(total, a)]
        require(all(clearing[j] == 0 for j in q)
                and all(h <= x + z for h, x, z in zip(total, a, clearing)),
                "failed localized divisibility certificate")

    height = max(map(len, blocks))
    require(height == e and (height + 1) * sum(a) < r * (A + height - 1),
            "no strict failure at the verified big-height")
    tick(VERIFY_END)
    return r, a


def main():
    full, current, last = [], None, None
    verifying = False

    def result(status, note, witness=None):
        checked = (
            "Over Q; groups are (n,e,m,B), with m distinct e-element supports. "
            "Use increasing support masks (bit j-1 denotes x_j), keeping the "
            "lexicographically least mask tuple under variable permutations. "
            "Weights are flattened in mask order then increasing variable order; "
            "B=2 uses all weights 1..2, B=3 uses weights 1..3 with at least one 3. "
            f"Fully covered groups up to relabeling: {full}."
        )
        if current is not None:
            checked += (f" Group {current}: no completed assignments." if last is None
                        else f" Group {current}: all eligible (mask tuple, weight tuple) "
                             f"lexicographically <= {last}.")
        return {"status": status, "checked": checked, "witness": witness, "note": note}

    try:
        grids = [(n, e, m) for n in (4, 5)
                 for e in range(3, min(4, n - 1) + 1) for m in (3, 4)]
        for B in (2, 3):
            # Smaller weight box first; within a shell, cheapest raw grids first.
            def size(g):
                n, e, m = g
                assignments = B ** (m * e) - (2 ** (m * e) if B == 3 else 0)
                return comb(comb(n, e), m) * assignments

            for n, e, m in sorted(grids, key=size):
                current, last = (n, e, m, B), None
                for masks in support_systems(n, e, m):
                    tick()
                    edges = [tuple(j for j in range(n) if s & (1 << j)) for s in masks]
                    # product streams tuples; no assignment or orbit catalogue is kept.
                    for weights in product(range(1, B + 1), repeat=m * e):
                        tick()
                        if B == 3 and 3 not in weights:
                            continue
                        rows = [tuple(zip(edge, weights[i * e:(i + 1) * e]))
                                for i, edge in enumerate(edges)]
                        A = initial_degree(n, rows)
                        u = violating_point(n, e, rows, A)
                        if u is not None:
                            c = {"field": "Q", "n": n, "e": e,
                                 "supports": [[j + 1 for j in edge] for edge in edges],
                                 "weights": [[w for _, w in row] for row in rows],
                                 "A": A, "u": [str(x) for x in u]}
                            verifying = True
                            c["r"], c["symbolic_monomial_exponents"] = verify(c, B)
                            last = (masks, weights)
                            return result("counterexample",
                                          "The verified symbolic monomial gives a strict violation.", c)
                        last = (masks, weights)
                full.append(current)
                current = None
        return result("none_found", "No strict violation occurred in the stated range.")
    except TimeoutError:
        if verifying:
            return result("error", "Independent verification timed out before certification.")
        return result("none_found", "The search reached its time cutoff after the stated prefix.")
    except Exception as exc:
        return result("error", f"The computation stopped with {type(exc).__name__}: {exc}.")


if __name__ == "__main__":
    print(json.dumps(main(), separators=(",", ":")))
```
