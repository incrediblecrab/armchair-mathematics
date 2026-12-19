```python
from collections import defaultdict
from itertools import combinations
from math import prod

import sympy as sp


N = 10
V = range(N)
BOUNDARY = {(i, i + 1) for i in range(N - 1)} | {(0, N - 1)}
FAN = {(0, i) for i in range(2, N - 1)}
BAD = ((0, 2), (2, 4), (0, 4), (0, 5), (5, 7), (7, 9), (5, 9))
GOOD = ((1, 3), (3, 6), (6, 8), (1, 8), (1, 6), (3, 5), (0, 8))
X = sp.symbols("a b c z d e f")  # Independent generators of Q(a,b,c,z,d,e,f).
POWERS = {(1, 8): 19, (3, 6): 1}


class AuditError(Exception):
    pass


def check(condition, reason):
    if not condition:
        raise AuditError(reason)


def edge(i, j):
    return min(i, j), max(i, j)


def crosses(e, f):
    a, b = e
    c, d = f
    return a < c < b < d or c < a < d < b


def triangulation(s):
    return (
        len(s) == len(set(s)) == N - 3
        and all(0 <= i < j < N and (i, j) not in BOUNDARY for i, j in s)
        and not any(crosses(e, f) for e, f in combinations(s, 2))
    )


def matrix(s):
    index = {e: k for k, e in enumerate(s)}
    edges = BOUNDARY | set(s)
    B = [[0] * len(s) for _ in s]
    for i, j, k in combinations(V, 3):
        sides = ((i, j), (j, k), (i, k))
        if all(e in edges for e in sides):
            for e, f in zip(sides, sides[1:] + sides[:1]):
                if e in index and f in index:
                    u, v = index[e], index[f]
                    B[u][v] += 1
                    B[v][u] -= 1
    check(all(type(b) is int and b == -B[j][i]
              for i, row in enumerate(B) for j, b in enumerate(row)),
          "Exchange matrix is not skew-symmetric integral")
    return B


def mutate(B, k):
    return [
        [-b if i == k or j == k else
         b + max(B[i][k], 0) * max(B[k][j], 0)
         - max(-B[i][k], 0) * max(-B[k][j], 0)
         for j, b in enumerate(row)]
        for i, row in enumerate(B)
    ]


def route_to_fan(s):
    t, route = set(s), []
    while t != FAN:
        edges = BOUNDARY | t
        for old in sorted(t - FAN):
            i, j = old
            new = tuple(v for v in V if edge(v, i) in edges and edge(v, j) in edges)
            check(len(new) == 2 and crosses(old, new), "Invalid flip quadrilateral")
            if new in FAN - t:
                route.append((old, new))
                t.remove(old)
                t.add(new)
                break
        else:
            raise AuditError("No flip increasing the fan found")
    return route


def comparison_variables(route):
    s = list(BAD)
    values = dict(zip(s, X, strict=True))
    B = matrix(s)
    for old, new in route:
        k = s.index(old)
        terms = [sorted(e for e, row in zip(s, B)
                        for _ in range(max(sign * row[k], 0)))
                 for sign in (1, -1)]

        i, j, h, l = sorted(old + new)
        opposite_pairs = (((i, j), (h, l)), ((i, l), (j, h)))
        ptolemy = [sorted(e for e in pair if e not in BOUNDARY)
                   for pair in opposite_pairs]
        check(sorted(terms) == sorted(ptolemy),
              "Coefficient-free exchange disagrees with the polygon flip")

        # The numerator is nonzero and independent of the replaced variable.
        # Thus this substitution is birational, preserving the generating basis.
        numerator = sum((prod(values[e] for e in term) for term in terms), sp.S.Zero)
        values[new] = sp.cancel(numerator / values.pop(old))
        s[k] = new
        B = mutate(B, k)
        check(B == matrix(s), "Matrix mutation disagrees with the polygon flip")

    check(set(values) == set(GOOD), "Mutation route missed the comparison seed")
    return values


def laurent_terms(expr):
    num, den = expr.as_numer_denom()
    dt = sp.Poly(den, *X, domain=sp.ZZ).terms()
    check(len(dt) == 1, "Reduced denominator is not a monomial")
    shift, divisor = dt[0]
    terms = {}
    for exps, coeff in sp.Poly(num, *X, domain=sp.ZZ).terms():
        c, rem = divmod(int(coeff), int(divisor))
        check(rem == 0 and c > 0, "Nonpositive or nonintegral Laurent coefficient")
        terms[tuple(a - b for a, b in zip(exps, shift))] = c
    return terms


def product_slice(factors, fixed, j):
    # Discard a partial exponent only if the remaining factors cannot reach
    # a fixed coordinate. Never prune on the varying coordinate.
    n = len(fixed)
    low, high, bounds = [0] * n, [0] * n, []
    for f in reversed(factors):
        bounds.append([(i, fixed[i] - high[i], fixed[i] - low[i])
                       for i in range(n) if i != j])
        for i in range(n):
            low[i] += min(e[i] for e in f)
            high[i] += max(e[i] for e in f)

    partial = {(0,) * n: 1}
    for f, limits in zip(factors, reversed(bounds)):
        nxt = defaultdict(int)
        for u, c in partial.items():
            for v, d in f.items():
                w = tuple(a + b for a, b in zip(u, v))
                if all(lo <= w[i] <= hi for i, lo, hi in limits):
                    nxt[w] += c * d
        partial = nxt
    return {e[j]: c for e, c in partial.items()}


def properties(h):
    if not h:
        return True, True
    v = [0] + [h.get(q, 0) for q in range(min(h), max(h) + 1)] + [0]
    lc = all(b * b >= a * c for a, b, c in zip(v, v[1:], v[2:]))
    peak = v.index(max(v))  # If a mode exists, the first maximum is a mode.
    um = all((a <= b if i < peak else a >= b)
             for i, (a, b) in enumerate(zip(v, v[1:])))
    return lc, um


def audit():
    n = len(BAD)
    print("Rank:", n, " field: Q(a,b,c,z,d,e,f); boundary edges = 1")
    if n < 4 or not all(triangulation(s) for s in (BAD, GOOD)):
        print("Rank or triangulation hypothesis failed.")
        return "DOES-NOT-REFUTE"
    if not (POWERS.keys() <= set(GOOD)
            and all(type(m) is int and m >= 0 for m in POWERS.values())):
        print("The given powers do not define a monomial in the comparison cluster.")
        return "DOES-NOT-REFUTE"

    fan_B = matrix(sorted(FAN))
    check(all(abs(b) == int(abs(i - j) == 1)
              for i, row in enumerate(fan_B) for j, b in enumerate(row)),
          "Fan matrix does not exhibit the required type A path")
    to_fan = route_to_fan(BAD)
    from_fan = [(v, u) for u, v in reversed(route_to_fan(GOOD))]
    values = comparison_variables(to_fan + from_fan)
    print("Test seed:", BAD, "exchange matrix:", matrix(BAD))
    print("Verified mutations to fan:", to_fan)
    print("Fan order:", sorted(FAN), "type A path matrix:", fan_B)
    print("Verified mutations from fan to comparison seed:", from_fan)

    exps = tuple(POWERS.get(e, 0) for e in GOOD)
    print("Comparison seed:", GOOD, "M exponent vector:", exps, "coefficient: 1")
    # In direction i the only nonzero slice is {exps[i]: 1}.
    rows = [properties({q: 1}) for q in exps] + [properties({})]
    good = tuple(all(row[k] for row in rows) for k in (0, 1))
    print("Comparison seed (log-concave, unimodal):", good)

    factors = []
    for e, m in POWERS.items():
        print(f"Test seed p{e[0]}{e[1]} =", values[e])
        factors.extend([laurent_terms(values[e])] * m)

    fixed = (-11, 8, -9, None, 4, -19, 3)
    h = product_slice(factors, fixed, BAD.index((0, 5)))
    qs = range(min(h, default=0), max(h, default=-1) + 1)
    print("Test seed exponents (None = q):", fixed)
    print("Slice (q, coefficient):", [(q, h.get(q, 0)) for q in qs],
          "; zero elsewhere")
    tested = properties(h)
    print("Test slice (log-concave, unimodal):", tested)
    for q in qs:
        a, b, c = (h.get(i, 0) for i in (q - 1, q, q + 1))
        if b * b < a * c:
            print(f"q={q}: {b}^2 = {b*b} < {a}*{c} = {a*c}")

    changed = [name for name, holds, slice_holds in
               zip(("log-concavity", "unimodality"), good, tested)
               if holds and not slice_holds]
    if changed:
        print("Seed dependence witnessed for:", ", ".join(changed))
        return "REFUTES"
    print("The specified slice does not witness a change; other test slices are unchecked.")
    return "UNDECIDED"


if __name__ == "__main__":
    try:
        verdict = audit()
    except AuditError as exc:
        print("Could not certify the construction:", exc)
        verdict = "UNDECIDED"
    print("VERDICT:", verdict)
```
