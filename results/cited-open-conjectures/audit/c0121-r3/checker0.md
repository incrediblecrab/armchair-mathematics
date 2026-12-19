```python
from collections import defaultdict
from itertools import combinations
from math import prod
from operator import add

import sympy as sp


N = 10
RIM = {(i, i + 1) for i in range(N - 1)} | {(0, N - 1)}
BAD = ((0, 2), (2, 4), (0, 4), (5, 7), (7, 9), (5, 9), (0, 5))
GOOD = ((1, 3), (1, 6), (1, 7), (1, 8), (1, 9), (3, 5), (3, 6))
FAN = tuple((0, j) for j in range(2, N - 1))
POWERS = {(1, 8): 19, (3, 6): 1}
FIXED = (-10, 6, -7, 2, -19, 6)


class Uncertified(Exception):
    pass


def check(condition, reason):
    if not condition:
        raise Uncertified(reason)


def check_triangulation(t):
    check(len(t) == len(set(t)) == N - 3, "Wrong number of distinct diagonals")
    check(all(0 <= i < j < N and (i, j) not in RIM for i, j in t),
          "Invalid internal diagonal")
    check(not any(a < c < b < d or c < a < d < b
                  for (a, b), (c, d) in combinations(t, 2)), "Crossing diagonals")
    # N-3 noncrossing internal diagonals triangulate a convex N-gon.


def exchange_matrix(t):
    sides = RIM | set(t)
    B = [[0] * len(t) for _ in t]
    for i, j, k in combinations(range(N), 3):
        cycle = ((i, j), (j, k), (i, k))
        if sides.issuperset(cycle):
            for u, v in zip(cycle, cycle[1:] + cycle[:1]):
                if u in t and v in t:
                    a, b = t.index(u), t.index(v)
                    B[a][b] += 1
                    B[b][a] -= 1
    check(all(B[i][j] == -B[j][i] for i in range(len(t)) for j in range(len(t))),
          "Exchange matrix is not skew-symmetric")
    return B


def path_to_fan(t):
    arcs = set(t)
    path = []
    while arcs != set(FAN):
        sides = RIM | arcs
        flip = next((((i, k), (0, j)) for i, k in sorted(arcs)
                     if i != 0 and (0, i) in sides and (0, k) in sides
                     for j in range(i + 1, k) if (i, j) in sides and (j, k) in sides),
                    None)
        check(flip is not None, "Could not extend the fan at vertex 0")
        old, new = flip
        arcs.remove(old)
        arcs.add(new)
        path.append(flip)
    return path


def mutate(B, k):
    return [[-b if i == k or j == k else
             b + max(B[i][k], 0) * max(B[k][j], 0)
             - max(-B[i][k], 0) * max(-B[k][j], 0)
             for j, b in enumerate(row)] for i, row in enumerate(B)]


def laurent_terms(f, symbols):
    num, den = f.as_numer_denom()
    divisor = sp.Poly(den, *symbols, domain=sp.QQ).terms()
    check(len(divisor) == 1, "Reduced denominator is not a monomial")
    shift, scale = divisor[0]
    terms = {}
    for exponent, coefficient in sp.Poly(num, *symbols, domain=sp.QQ).terms():
        c = coefficient / scale
        check(c.is_Integer and c > 0, "Nonpositive or nonintegral support coefficient")
        terms[tuple(a - b for a, b in zip(exponent, shift))] = int(c)
    return terms


def product_slice(factors, fixed):
    m = len(fixed)
    bounds = [None] * (len(factors) + 1)
    bounds[-1] = ((0,) * m, (0,) * m)
    for k in reversed(range(len(factors))):
        lo, hi = bounds[k + 1]
        bounds[k] = (
            tuple(lo[i] + min(e[i] for e in factors[k]) for i in range(m)),
            tuple(hi[i] + max(e[i] for e in factors[k]) for i in range(m)),
        )

    poly = {(0,) * (m + 1): 1}
    for factor, (lo, hi) in zip(factors, bounds[1:]):
        # Discard a partial exponent only if the remaining factors cannot
        # reach the target in some fixed coordinate. Never constrain h.
        lower = tuple(fixed[i] - hi[i] for i in range(m))
        upper = tuple(fixed[i] - lo[i] for i in range(m))
        nxt = defaultdict(int)
        for e, c in poly.items():
            for d, v in factor.items():
                s = tuple(map(add, e, d))
                if all(lower[i] <= s[i] <= upper[i] for i in range(m)):
                    nxt[s] += c * v
        poly = nxt
    check(all(e[:-1] == fixed for e in poly), "Slice projection mismatch")
    return {e[-1]: c for e, c in poly.items()}


def slice_properties(row):
    if not row:
        return True, True
    # The two exterior tails are zero; internal missing entries matter.
    a = [row.get(q, 0) for q in range(min(row), max(row) + 1)]
    lc = all(a[i] ** 2 >= a[i - 1] * a[i + 1] for i in range(1, len(a) - 1))
    peak = a.index(max(a))  # If any mode works, the first maximum works.
    unimodal = (all(a[i] <= a[i + 1] for i in range(peak)) and
                all(a[i] >= a[i + 1] for i in range(peak, len(a) - 1)))
    return lc, unimodal


def audit():
    x = sp.symbols("a b c d e f h")
    n = len(BAD)
    for t in (BAD, GOOD, FAN):
        check_triangulation(t)
    check(n == len(x) == len(FIXED) + 1 and n >= 4, "Rank hypothesis failed")
    check(set(BAD) != set(GOOD), "Initial clusters are not distinct")
    check(POWERS.keys() <= set(GOOD) and
          all(type(v) is int and v >= 0 for v in POWERS.values()),
          "Not a nonnegative monomial in the specified good cluster")

    fan_B = exchange_matrix(FAN)
    check(all(abs(fan_B[i][j]) == int(abs(i - j) == 1)
              for i in range(n) for j in range(n)), "Fan matrix is not a unit-arrow path")
    forward = path_to_fan(BAD)
    onward = [(new, old) for old, new in reversed(path_to_fan(GOOD))]

    t, values = list(BAD), list(x)
    B = exchange_matrix(t)
    print("Rank:", n, "; starting field: Q(a,b,c,d,e,f,h); boundary edges: 1")
    print("Bad seed order:", BAD, "; exchange matrix:", B)
    for old, new in forward + onward:
        k = t.index(old)
        a, b, c, d = sorted(old + new)
        check({old, new} == {(a, c), (b, d)}, "Invalid flip diagonals")
        pairs = (((a, b), (c, d)), ((a, d), (b, c)))
        check(all(side in RIM or side in t for pair in pairs for side in pair),
              "Missing quadrilateral side")
        ptolemy = sorted(tuple(pair.count(arc) for arc in t) for pair in pairs)
        exchange = sorted(tuple(max(sign * row[k], 0) for row in B) for sign in (-1, 1))
        check(ptolemy == exchange, "Ptolemy differs from coefficient-free seed mutation")
        numerator = sum(prod(v**e for v, e in zip(values, term) if e) for term in exchange)
        values[k] = sp.cancel(numerator / values[k])
        t[k] = new
        B = mutate(B, k)
        check(B == exchange_matrix(t), "Matrix mutation differs from flipped triangulation")

    check(set(t) == set(GOOD), "Mutation path did not reach the good cluster")
    print("Checked bad -> fan flips:", forward, "; fan -> good flips:", onward)
    print("Fan order:", FAN, "; path exchange matrix:", fan_B, "; type: A" + str(n))
    print("Each exchange is reversible (old = numerator/new), so the reached",
          "clusters are generating transcendence bases of the same field.")

    good_exp = tuple(POWERS.get(arc, 0) for arc in GOOD)
    print("Good seed order:", GOOD, "; M exponent vector:", good_exp, "; coefficient: 1")
    # In each direction there is one singleton slice; every other slice is zero.
    tests = [slice_properties({q: 1}) for q in good_exp] + [slice_properties({})]
    good = tuple(all(test[i] for test in tests) for i in (0, 1))
    print("Good polynomial (log-concave, unimodal):", good)

    factors = []
    for arc, power in POWERS.items():
        f = values[t.index(arc)]
        terms = laurent_terms(f, x)
        print(f"p{arc[0]}{arc[1]} in bad seed =", f)
        factors.extend([terms] * power)

    row = product_slice(factors, FIXED)
    qs = range(min(row, default=0), max(row, default=-1) + 1)
    print("Bad slice at", FIXED, "(h exponent, coefficient; zero elsewhere):",
          [(q, row.get(q, 0)) for q in qs])
    bad_slice = slice_properties(row)
    print("Bad slice (log-concave, unimodal):", bad_slice)
    for q in qs:
        square = row.get(q, 0) ** 2
        neighbors = row.get(q - 1, 0) * row.get(q + 1, 0)
        if square < neighbors:
            print(f"At h exponent {q}: coefficient squared {square} < neighbor product {neighbors}")

    check(any(g and not b for g, b in zip(good, bad_slice)),
          "The specified slice does not witness a difference; other bad slices were not tested")
    print("VERDICT: REFUTES")


if __name__ == "__main__":
    try:
        audit()
    except Uncertified as exc:
        print("Reason:", exc)
        print("VERDICT: UNDECIDED")
```
