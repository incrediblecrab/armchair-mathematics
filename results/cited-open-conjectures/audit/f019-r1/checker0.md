```python
from collections import Counter
from itertools import combinations
from math import comb, gcd, prod

import sympy as sp


N = 8
BOUNDARY = {(i, i + 1) for i in range(N - 1)} | {(0, N - 1)}


def verify(condition, reason):
    if not condition:
        print("Reason:", reason)
        print("VERDICT: UNDECIDED")
        raise SystemExit


def crosses(s, t):
    a, b = s
    c, d = t
    return a < c < b < d or c < a < d < b


def exchange_matrix(t):
    n = len(t)
    verify(len(set(t)) == n == N - 3, "Wrong number of distinct diagonals")
    verify(all(0 <= i < j < N and (i, j) not in BOUNDARY for i, j in t),
           "Invalid internal diagonal")
    verify(not any(crosses(u, v) for u, v in combinations(t, 2)),
           "Crossing diagonals in a proposed triangulation")

    edges = BOUNDARY | set(t)
    index = {edge: i for i, edge in enumerate(t)}
    B = sp.zeros(n)
    triangles = 0
    for i, j, k in combinations(range(N), 3):
        sides = ((i, j), (j, k), (i, k))
        if all(s in edges for s in sides):
            triangles += 1
            for u, v in zip(sides, sides[1:] + sides[:1]):
                if u in index and v in index:
                    B[index[u], index[v]] += 1
                    B[index[v], index[u]] -= 1
    verify(triangles == N - 2 and B == -B.T, "Invalid triangulation matrix")
    return B


def flip(t, values, B, new):
    slots = [i for i, old in enumerate(t) if crosses(old, new)]
    verify(len(slots) == 1, f"Not a single flip: inserting {new}")
    k, = slots
    a, b, c, d = sorted(t[k] + new)
    sides = dict.fromkeys(BOUNDARY, sp.S.One)
    sides.update(zip(t, values))
    pairs = (((a, b), (c, d)), ((a, d), (b, c)))
    verify(all(s in sides for pair in pairs for s in pair), "Missing flip side")
    numerator = sum(sides[u] * sides[v] for u, v in pairs)

    n = len(t)
    exchange = sum(prod(values[i] ** max(0, sign * B[i, k]) for i in range(n))
                   for sign in (-1, 1))
    verify(sp.cancel(numerator - exchange) == 0,
           "Ptolemy numerator disagrees with coefficient-free seed mutation")

    def mutated_entry(i, j):
        if i == k or j == k:
            return -B[i, j]
        u, v = B[i, k], B[k, j]
        return B[i, j] + max(u, 0) * max(v, 0) - max(-u, 0) * max(-v, 0)

    values[k] = sp.cancel(numerator / values[k])
    t[k] = new
    new_B = exchange_matrix(t)
    verify(new_B == sp.Matrix(n, n, mutated_entry), "Matrix mutation mismatch")
    return new_B


def laurent_terms(expr, symbols):
    num, den = sp.fraction(sp.cancel(expr))
    dt = sp.Poly(den, *symbols, domain=sp.ZZ).terms()
    verify(len(dt) == 1 and dt[0][1] == 1, "Expected a monomial denominator")
    shift = dt[0][0]
    terms = {tuple(i - j for i, j in zip(e, shift)): int(c)
             for e, c in sp.Poly(num, *symbols, domain=sp.ZZ).terms()}
    verify(terms and all(c > 0 for c in terms.values()),
           "Expected a nonzero Laurent polynomial positive on its support")
    return terms


def power_coefficient_oracle(terms, degree):
    # For multiplicities m, the top rows of A*m give the exponent and
    # the last row gives the number of factors. Full column rank gives
    # at most one multinomial contribution to each requested coefficient.
    A = sp.Matrix([e + (1,) for e in terms]).T
    rows = A.T.rref()[1]
    verify(len(rows) == A.cols, "Power support is not affinely independent")
    inverse = A.extract(rows, range(A.cols)).inv()

    def coefficient(exponent):
        target = sp.Matrix(exponent + (degree,))
        m = inverse * sp.Matrix([target[i] for i in rows])
        if A * m != target or any(v.is_integer is not True or v < 0 for v in m):
            return 0
        result, left = 1, degree
        for k, c in zip(map(int, m), terms.values()):
            result *= comb(left, k) * c**k
            left -= k
        return result

    return coefficient


def main():
    t = [(0, 4), (1, 3), (1, 4), (4, 6), (0, 6)]
    symbols = sp.symbols("a b c d e")
    values = list(symbols)
    n = len(t)
    B = exchange_matrix(t)
    verify(len(set(symbols)) == n and n in (4, 5, 6), "Rank outside the target")
    print("Rank:", n, " initial diagonals in (a,b,c,d,e) order:", t)
    print("Boundary edges all 1; initial exchange matrix:", B.tolist())
    print("Initial seed is a fan:", bool(set.intersection(*(set(s) for s in t))))

    for new in ((0, 3), (0, 2), (0, 5)):
        B = flip(t, values, B, new)
    order = sorted(range(n), key=t.__getitem__)
    F = B.extract(order, order)
    cartan = sp.Matrix(n, n, lambda i, j: 2 if i == j else -abs(F[i, j]))
    type_A = sp.Matrix(n, n, lambda i, j: 2 if i == j else -int(abs(i - j) == 1))
    verify(cartan == type_A, "Reachable Cartan counterpart does not certify type A")
    print(f"Finite type A_{n} certificate:", [t[i] for i in order], cartan.tolist())

    powers = {(2, 7): 2, (3, 5): 2000}
    for new in ((3, 5), (2, 5), (5, 7), (2, 7)):
        B = flip(t, values, B, new)
    verify(set(powers) <= set(t) and all(type(m) is int and m >= 0
                                         for m in powers.values()),
           "No common-cluster nonnegative-power certificate")
    print("Reached cluster:", t, " exponent vector:", [powers.get(s, 0) for s in t])

    P = laurent_terms(values[t.index((2, 7))], symbols)
    Q = laurent_terms(values[t.index((3, 5))], symbols)
    print("p27 Laurent terms (exponent: coefficient):", P)
    print("p35 Laurent terms (exponent: coefficient):", Q)

    small = {(0,) * n: 1}
    for _ in range(powers[(2, 7)]):
        out = Counter()
        for u, a in small.items():
            for v, b in P.items():
                out[tuple(i + j for i, j in zip(u, v))] += a * b
        small = out
    large_coeff = power_coefficient_oracle(Q, powers[(3, 5)])

    row = []
    for c in (-102, -101, -100):
        exponent = (-1820, 98, c, -1900, 1818)
        value = sum(a * large_coeff(tuple(i - j for i, j in zip(exponent, u)))
                    for u, a in small.items())
        row.append(value)
        print("Coefficient at", exponent, "=", value)

    common = gcd(*row)
    if common:
        print("Triple divided by its gcd:", tuple(v // common for v in row))
    left, middle, right = row
    valley = middle < min(left, right)
    print("Middle squared < left times right:", middle * middle < left * right)
    print("Strict valley within one fixed slice:", valley)
    verify(valley, "The tested triple did not establish a unimodality violation")
    print("VERDICT: REFUTES")


if __name__ == "__main__":
    main()
```
