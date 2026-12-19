```python
from collections import defaultdict
from itertools import combinations
from math import prod

import sympy as sp


N = 8


def edge(i, j):
    return (i, j) if i < j else (j, i)


BOUNDARY = {edge(i, (i + 1) % N) for i in range(N)}


def crosses(e, f):
    a, b = e
    c, d = f
    return a < c < b < d or c < a < d < b


def is_triangulation(T):
    return (
        len(T) == len(set(T)) == N - 3
        and all(0 <= i < j < N and (i, j) not in BOUNDARY for i, j in T)
        and not any(crosses(e, f) for e, f in combinations(T, 2))
    )


def exchange_matrix(T):
    slots = {e: k for k, e in enumerate(T)}
    edges = BOUNDARY.union(T)
    B = sp.zeros(len(T))
    for i, j, k in combinations(range(N), 3):
        sides = ((i, j), (j, k), (i, k))
        if all(e in edges for e in sides):
            for e, f in zip(sides, sides[1:] + sides[:1]):
                if e in slots and f in slots:
                    B[slots[e], slots[f]] += 1
                    B[slots[f], slots[e]] -= 1
    return B


def mutate_matrix(B, k):
    def entry(i, j):
        if i == k or j == k:
            return -B[i, j]
        x, y = B[i, k], B[k, j]
        return B[i, j] + max(x, 0) * max(y, 0) - max(-x, 0) * max(-y, 0)

    return sp.Matrix(B.rows, B.cols, entry)


class AuditError(Exception):
    pass


def require(condition, reason):
    if not condition:
        raise AuditError(reason)


def laurent_terms(expr, gens):
    num, den = sp.fraction(sp.cancel(expr))
    dt = sp.Poly(den, *gens, domain=sp.ZZ).terms()
    require(len(dt) == 1, "Reduced denominator is not a monomial")
    shift, scale = dt[0]
    terms = {}
    for exponent, coeff in sp.Poly(num, *gens, domain=sp.ZZ).terms():
        if coeff:
            value = sp.Rational(coeff, scale)
            key = tuple(a - b for a, b in zip(exponent, shift))
            terms[key] = int(value) if value.q == 1 else value
    return terms


def multiply(P, Q):
    result = defaultdict(int)
    for e, a in P.items():
        for f, b in Q.items():
            result[tuple(i + j for i, j in zip(e, f))] += a * b
    return {e: c for e, c in result.items() if c}


def shifted(e, j, delta):
    return e[:j] + (e[j] + delta,) + e[j + 1:]


def audit():
    T = [(0, 4), (1, 3), (1, 4), (4, 6), (0, 6)]
    gens = sp.symbols("a b c d f")
    values = list(gens)
    powers = {(3, 5): 24, (2, 7): 1}
    n = len(T)

    rank_ok = n >= 3 and n in (4, 5, 6)
    tri_ok = is_triangulation(T)
    print("Initial diagonals:", T, "in variable order", gens)
    print("Rank:", n, "in requested range:", rank_ok, "triangulation:", tri_ok)
    print("Fan initial seed:", any(all(i in e for e in T) for i in range(N)))
    if not (tri_ok and rank_ok):
        return "DOES-NOT-REFUTE"

    B = exchange_matrix(T)
    seed_ok = len(set(gens)) == n and B.shape == (n, n) and B == -B.T
    print("Initial exchange matrix:", B.tolist())
    print("Square skew-symmetric seed on independent indeterminates:", seed_ok)
    print("Ambient field: Q(a,b,c,d,f); boundary edges = 1; no frozen variables")
    if not seed_ok:
        return "DOES-NOT-REFUTE"

    # The first three flips reach a fan for the Cartan test. The rest
    # reach a common cluster for the factors. Compute each new arc and
    # rational function rather than assuming either from its claimed value.
    path = [(1, 4), (1, 3), (4, 6), (0, 3), (0, 4), (0, 5), (0, 6), (2, 4)]
    for step, old in enumerate(path, 1):
        require(old in T, f"Missing diagonal {old} at step {step}")
        k = T.index(old)
        edges = BOUNDARY.union(T)
        i, j = old
        new = tuple(w for w in range(N)
                    if edge(i, w) in edges and edge(j, w) in edges)
        require(len(new) == 2 and crosses(old, new), f"Invalid flip at {old}")

        pos = prod(x ** max(B[r, k], 0) for r, x in enumerate(values))
        neg = prod(x ** max(-B[r, k], 0) for r, x in enumerate(values))
        values[k] = sp.cancel((pos + neg) / values[k])
        B = mutate_matrix(B, k)
        T[k] = new
        require(is_triangulation(T) and B == exchange_matrix(T),
                f"Seed mutation and polygon flip disagree at step {step}")
        print(f"Mutation {step}: slot {k + 1}, {old} -> {new}")

        if step == 3:
            fan = [(0, v) for v in range(2, N - 1)]
            require(set(T) == set(fan), "Did not reach the fan certificate")
            order = [T.index(e) for e in fan]
            cartan = 2 * sp.eye(n) - B.extract(order, order).applyfunc(abs)
            type_A = sp.Matrix(n, n, lambda r, s:
                               2 if r == s else -int(abs(r - s) == 1))
            print("Reachable Cartan counterpart in fan order:", cartan.tolist())
            print(f"Finite type A_{n} by the Cartan criterion:", cartan == type_A)
            require(cartan == type_A, "Finite-type certificate not established")

    compatible = not any(crosses(e, f) for e, f in combinations(powers, 2))
    exponents_ok = all(type(m) is int and m >= 0 for m in powers.values())
    print("Factors noncrossing:", compatible, "nonnegative integer powers:", exponents_ok)
    if not (compatible and exponents_ok):
        return "DOES-NOT-REFUTE"
    require(all(e in T for e in powers), "Did not reach a common cluster")
    print("Common cluster:", T, "exponent vector:", [powers.get(e, 0) for e in T])

    variables = dict(zip(T, values))
    u, v = variables[(2, 7)], variables[(3, 5)]
    print("Rebuilt p27 =", u)
    print("Rebuilt p35 =", v)
    a, b, c, d, f = gens
    claimed_u = ((a + d) * (1 + c + a*b) + f*c*(1 + c)) / (a*b*c*f)
    claimed_v = (d + a*b*d + a*c + f*c) / (a*c*d)
    print("Claimed Laurent expression agrees factor by factor:",
          sp.cancel(u - claimed_u) == 0 and sp.cancel(v - claimed_v) == 0)

    P = {(0,) * n: 1}
    for e, power in powers.items():
        factor = laurent_terms(variables[e], gens)
        for _ in range(power):
            P = multiply(P, factor)

    domain_ok = bool(P) and all(c >= 0 for c in P.values())
    print("Nonzero Laurent polynomial with nonnegative coefficients:", domain_ok)
    require(domain_ok, "Definition 3.1 coefficient conditions not established")
    bounds = [(min(e[j] for e in P), max(e[j] for e in P)) for j in range(n)]
    print("Support size:", len(P), "exponent bounds:", bounds)

    # A missing endpoint (including outside the box) makes the RHS zero.
    # Enumerating positive endpoint pairs also tests centers absent from P.
    tested = failures = 0
    witness = None
    for left, al in P.items():
        for j in range(n):
            right = shifted(left, j, 2)
            if right not in P:
                continue
            tested += 1
            mid = shifted(left, j, 1)
            am, ar = P.get(mid, 0), P[right]
            if am * am < al * ar:
                failures += 1
                if witness is None:
                    witness = j, left, mid, right, al, am, ar

    print("Positive-RHS coordinate comparisons:", tested, "violations:", failures)
    if witness is None:
        return "DOES-NOT-REFUTE"

    j, left, mid, right, al, am, ar = witness
    lo, hi = bounds[j]
    print(f"Row varying {gens[j]} from {lo} to {hi}, other exponents as in {mid}:",
          [P.get(shifted(mid, j, q - mid[j]), 0) for q in range(lo, hi + 1)])
    print("Witness exponents and coefficients:", [(left, al), (mid, am), (right, ar)])
    print(f"{am}^2 = {am * am} < {al} * {ar} = {al * ar}")
    return "REFUTES"


if __name__ == "__main__":
    try:
        verdict = audit()
    except AuditError as exc:
        print("Reason:", exc)
        verdict = "UNDECIDED"
    print("VERDICT:", verdict)
```
