```python
from collections import defaultdict
from itertools import combinations
from operator import add

import sympy as sp


N = 10
T = ((0, 5), (1, 4), (1, 5), (2, 4), (0, 8), (6, 8), (5, 8))
U = ((2, 9), (3, 7), (0, 2), (7, 9), (2, 7), (3, 5), (3, 6))
POWERS = (1, 1, 28, 4, 0, 0, 0)
X = sp.symbols("z a b c d e f")
n = len(T)
BOUNDARY = {(i, i + 1) for i in range(N - 1)} | {(0, N - 1)}
FAN = tuple((0, j) for j in range(2, N - 1))


class CertificateError(Exception):
    pass


def check(condition, reason):
    if not condition:
        raise CertificateError(reason)


def name(edge):
    return "".join(map(str, edge))


def faces(cluster):
    edges = BOUNDARY.union(cluster)
    return [(a, b, c) for a, b, c in combinations(range(N), 3)
            if (a, b) in edges and (b, c) in edges and (a, c) in edges]


def seed(cluster):
    check(len(set(cluster)) == len(cluster) == N - 3, "Wrong diagonal count")
    check(all(0 <= a < b < N and (a, b) not in BOUNDARY for a, b in cluster),
          "Invalid diagonal")
    check(not any(a < c < b < d or c < a < d < b
                  for (a, b), (c, d) in combinations(cluster, 2)),
          "Crossing diagonals")
    triangles = faces(cluster)
    check(len(triangles) == N - 2, "Wrong triangle count")

    pos = {edge: i for i, edge in enumerate(cluster)}
    B = [[0] * n for _ in cluster]
    for a, b, c in triangles:
        cycle = ((a, b), (b, c), (a, c))
        for u, v in zip(cycle, cycle[1:] + cycle[:1]):
            if u in pos and v in pos:
                i, j = pos[u], pos[v]
                B[i][j] += 1
                B[j][i] -= 1
    check(all(B[i][j] == -B[j][i] for i in range(n) for j in range(n)),
          "Exchange matrix is not skew-symmetric")
    return triangles, B


def flip_data(triangles, old):
    tips = sorted(v for face in triangles if all(u in face for u in old)
                  for v in face if v not in old)
    check(len(tips) == 2 and tips[0] != tips[1], "Missing flip quadrilateral")
    new = tuple(tips)
    a, b, c, d = sorted(old + new)
    check({old, new} == {(a, c), (b, d)}, "Invalid flip diagonals")
    return new, (((a, b), (c, d)), ((a, d), (b, c)))


def route_to_fan(cluster):
    current = set(cluster)
    route = []
    while current != set(FAN):
        triangles = faces(current)
        old = next(((b, c) for a, b, c in triangles
                    if a == 0 and (b, c) in current), None)
        check(old is not None, "No triangle extending the fan")
        new, _ = flip_data(triangles, old)
        check(new in FAN and new not in current, "Fan did not grow")
        current.remove(old)
        current.add(new)
        route.append((old, new))
    return route


def mutate_matrix(B, k):
    C = [row[:] for row in B]
    for i in range(n):
        for j in range(n):
            a, b = B[i][k], B[k][j]
            C[i][j] = (-B[i][j] if k in (i, j) else
                       B[i][j] + max(a, 0) * max(b, 0) - max(-a, 0) * max(-b, 0))
    return C


def construct():
    check(n == len(X) == N - 3 and n >= 4, "Rank hypothesis failed")
    check(len(POWERS) == len(U) and all(type(m) is int and m >= 0 for m in POWERS),
          "Invalid cluster-monomial exponents")
    triangles, B = seed(T)
    _, BU = seed(U)
    _, BF = seed(FAN)
    check(all(abs(BF[i][j]) == int(abs(i - j) == 1)
              for i in range(n) for j in range(n)), "Fan quiver is not a path")
    print(f"rank={n}; field=Q({','.join(map(str, X))}); all boundary sides=1")
    print("T diagonals:", tuple(map(name, T)), "variables:", X, "B_T:", B)
    print("U diagonals:", tuple(map(name, U)), "M exponents:", POWERS, "B_U:", BU)
    print("fan diagonals:", tuple(map(name, FAN)), "path matrix:", BF)

    to_fan, from_u = route_to_fan(T), route_to_fan(U)
    path = to_fan + [(b, a) for a, b in reversed(from_u)]
    cluster = list(T)
    value = dict.fromkeys(BOUNDARY, sp.Integer(1))
    value.update(zip(T, X, strict=True))
    for old, expected in path:
        new, pairs = flip_data(triangles, old)
        check(old in cluster and new == expected and new not in cluster,
              "Invalid step on T-to-U path")
        k = cluster.index(old)

        # Compare the two exchange monomials before substituting any expressions.
        ptolemy = sorted(tuple(sorted(e for e in pair if e not in BOUNDARY))
                         for pair in pairs)
        exchange = sorted(tuple(sorted(cluster[i] for i in range(n)
                                       for _ in range(max(0, sign * B[i][k]))))
                          for sign in (-1, 1))
        check(ptolemy == exchange, "Ptolemy does not match coefficient-free mutation")
        numerator = sum(value[a] * value[b] for a, b in pairs)
        value[new] = sp.cancel(numerator / value.pop(old))
        check(value[new] != 0, "Zero exchange variable")
        cluster[k] = new
        triangles, C = seed(cluster)
        check(C == mutate_matrix(B, k), "Matrix mutation disagrees with flip")
        B = C

    check(set(cluster) == set(U), "Path did not reach U")
    print("Verified T -> fan -> U flips:", " ".join(name(a) + "->" + name(b)
                                                      for a, b in path))
    print("Type A path reached. T starts with independent indeterminates; each verified"
          " exchange is invertible by the same numerator in the unchanged variables,"
          " so every visited cluster is a basis generating the same rational field.")
    return [value[e] for e in U]


def laurent_terms(expr):
    num, den = expr.as_numer_denom()
    denominator = sp.Poly(den, *X, domain=sp.ZZ).terms()
    check(len(denominator) == 1, "Non-monomial Laurent denominator")
    shift, scale = denominator[0]
    terms = {}
    for exponent, coefficient in sp.Poly(num, *X, domain=sp.ZZ).terms():
        c, remainder = divmod(int(coefficient), int(scale))
        check(remainder == 0 and c > 0, "Nonpositive or nonintegral support coefficient")
        terms[tuple(a - b for a, b in zip(exponent, shift))] = c
    return terms


def multiply(left, right):
    result = defaultdict(int)
    for a, c in left.items():
        for b, d in right.items():
            result[tuple(map(add, a, b))] += c * d
    return result


def expand_in_T(values):
    one = {(0,) * n: 1}
    result = one
    for edge, expr, m in zip(U, values, POWERS, strict=True):
        if m:
            print(f"p{name(edge)} in T = {expr}; multiplicity={m}")
            factor = laurent_terms(expr)
            power = one
            for _ in range(m):
                power = multiply(power, factor)
            result = multiply(result, power)
    return result


def classify(tag, labels, polynomial):
    check(polynomial and all(len(e) == n and type(c) is int and c > 0
                             for e, c in polynomial.items()), "Invalid Laurent support")
    print(f"{tag}: terms={len(polynomial)}, coefficient sum={sum(polynomial.values())}")
    lc = unimodal = True
    for j, label in enumerate(labels):
        rows = defaultdict(dict)
        for e, c in polynomial.items():
            rows[e[:j] + e[j + 1:]][e[j]] = c
        bad_lc = bad_um = 0
        for fixed, row in rows.items():
            if len(row) == 1:
                continue
            lo, hi = min(row), max(row)
            # All omitted rows and both exterior tails are zero; retain every interior zero.
            a = [row.get(q, 0) for q in range(lo, hi + 1)]
            h = next((i for i in range(1, len(a) - 1)
                      if a[i] ** 2 < a[i - 1] * a[i + 1]), None)
            if h is not None:
                bad_lc += 1
                if lc:
                    print(f"{tag} LC witness: {label}, other exponents={fixed},"
                          f" q={lo + h}, triple={a[h-1:h+2]},"
                          f" {a[h]**2} < {a[h-1]*a[h+1]}")
                    lc = False

            # A finite nonnegative row has no mode exactly when a fall precedes a rise.
            fall = next((i for i in range(len(a) - 1) if a[i] > a[i + 1]), None)
            if fall is not None:
                rise = next((i for i in range(fall + 1, len(a) - 1)
                             if a[i] < a[i + 1]), None)
                if rise is not None:
                    bad_um += 1
                    if unimodal:
                        print(f"{tag} unimodality witness: {label}, other exponents={fixed},"
                              f" q={lo}..{hi}: {a}; fall at {lo+fall}, rise at {lo+rise}")
                        unimodal = False
        print(f"{tag} {label}: nonzero slices={len(rows)},"
              f" failing log-concavity={bad_lc}, failing unimodality={bad_um}")
    print(f"{tag}: log-concave={lc}, unimodal={unimodal}")
    return lc, unimodal


def main():
    values = construct()
    in_u = classify("U", tuple(map(name, U)), {POWERS: 1})
    in_t = classify("T", tuple(map(str, X)), expand_in_T(values))
    print("VERDICT: REFUTES" if in_u != in_t else "VERDICT: DOES-NOT-REFUTE")


if __name__ == "__main__":
    try:
        main()
    except CertificateError as error:
        print("Certificate failure:", error)
        print("VERDICT: UNDECIDED")
```
