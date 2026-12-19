```python
from collections import Counter
from itertools import combinations
from operator import add, sub

N = 10
NAMES = ("a", "b", "c", "d", "e", "f", "z")
INITIAL = ((0, 4), (1, 3), (1, 4), (6, 8), (0, 6), (0, 8), (0, 5))
TARGET = ((0, 2), (2, 9), (3, 9), (3, 7), (3, 5), (5, 7), (7, 9))
POWERS = {(2, 9): 1, (3, 7): 14}
FIXED = (-6, 7, -8, -14, 13, 0)
R = len(INITIAL)
BOUNDARY = {(i, i + 1) for i in range(N - 1)} | {(0, N - 1)}
ONE = Counter({(0,) * R: 1})


class Uncertified(Exception):
    pass


def require(condition, reason):
    if not condition:
        raise Uncertified(reason)


def crosses(h, t):
    a, b = h
    c, d = t
    return a < c < b < d or c < a < d < b


def multiply(p, r, cap=None):
    out = Counter()
    for u, a in p.items():
        for v, b in r.items():
            w = tuple(map(add, u, v))
            if cap is None or all(w[i] <= cap[i] for i in range(len(cap))):
                out[w] += a * b
    return out


def seed(T):
    require(len(set(T)) == len(T) == N - 3, "Wrong number of distinct diagonals")
    require(all(0 <= a < b < N and (a, b) not in BOUNDARY for a, b in T),
            "Invalid internal diagonal")
    require(not any(crosses(h, t) for h, t in combinations(T, 2)),
            "Crossing diagonals in a proposed triangulation")

    edges = BOUNDARY.union(T)
    index = {h: i for i, h in enumerate(T)}
    triangles = []
    B = [[0] * R for _ in T]
    for i, j, k in combinations(range(N), 3):
        cycle = ((i, j), (j, k), (i, k))
        if edges.issuperset(cycle):
            triangles.append(cycle)
            for h, t in zip(cycle, cycle[1:] + cycle[:1]):
                if h in index and t in index:
                    a, b = index[h], index[t]
                    B[a][b] += 1
                    B[b][a] -= 1
    require(len(triangles) == N - 2, "Incorrect triangle count")
    require(all(type(B[i][j]) is int and B[i][j] == -B[j][i]
                for i in range(R) for j in range(R)), "Invalid exchange matrix")
    return triangles, B


def polygon_variables():
    # Exponent tuples represent formal Laurent monomials in independent generators.
    P = dict.fromkeys(BOUNDARY, ONE)
    for k, h in enumerate(INITIAL):
        P[h] = Counter({tuple(int(i == k) for i in range(R)): 1})

    cuts = {h: [k for k, t in enumerate(INITIAL) if crosses(h, t)]
            for h in combinations(range(N), 2) if h not in P}
    for h in sorted(cuts, key=lambda t: len(cuts[t])):
        require(cuts[h], f"No initial diagonal crosses {h}")
        k = cuts[h][0]
        a, b, c, d = sorted(h + INITIAL[k])
        sides = ((a, b), (c, d), (a, d), (b, c))
        # These sides cross fewer initial diagonals. Ptolemy divides by x_k.
        require(all(s in P for s in sides), f"Missing Ptolemy dependency for {h}")
        rhs = multiply(P[a, b], P[c, d]) + multiply(P[a, d], P[b, c])
        P[h] = Counter({u[:k] + (u[k] - 1,) + u[k + 1:]: v for u, v in rhs.items()})
    return P


def mutate(B, k):
    C = [row.copy() for row in B]
    for i in range(R):
        for j in range(R):
            a, b = B[i][k], B[k][j]
            if i == k or j == k:
                C[i][j] = -B[i][j]
            else:
                C[i][j] += max(a, 0) * max(b, 0) - max(-a, 0) * max(-b, 0)
    return C


def walk(T, moves, P):
    triangles, B = seed(T)
    history = []
    for old in moves:
        require(old in T, f"Cannot flip absent diagonal {old}")
        k = T.index(old)
        adj = [tri for tri in triangles if old in tri]
        vertices = {v for tri in adj for side in tri for v in side}
        new = tuple(sorted(vertices.difference(old)))
        require(len(adj) == 2 and len(new) == 2, f"Invalid flip quadrilateral at {old}")

        pos, neg = ONE, ONE
        for h, row in zip(T, B):
            for _ in range(max(row[k], 0)):
                pos = multiply(pos, P[h])
            for _ in range(max(-row[k], 0)):
                neg = multiply(neg, P[h])
        # The nonzero exchange numerator excludes slot k, so the flip is birational.
        require(multiply(P[old], P[new]) == pos + neg and bool(pos + neg),
                f"Coefficient-free variable mutation failed at {old}")
        T[k] = new
        triangles, C = seed(T)
        require(C == mutate(B, k), f"Matrix mutation failed at {old}")
        B = C
        history.append((old, new))
    print("Certified seed flips (removed, inserted):", history)
    return B


def extract_slice(P):
    shift = [0] * R
    factors = []
    for h, power in POWERS.items():
        p = P[h]
        require(p and all(type(c) is int and c > 0 for c in p.values()),
                f"Nonnegativity or integrality not certified for p{h}")
        print(f"p{h} (exponent tuple, coefficient):", sorted(p.items()))
        low = tuple(min(u[i] for u in p) for i in range(R))
        shifted = {tuple(map(sub, u, low)): c for u, c in p.items()}
        factors.extend([shifted] * power)
        for i in range(R):
            shift[i] += power * low[i]

    # All shifted factor exponents are nonnegative: an overshoot cannot return.
    cap = tuple(FIXED[i] - shift[i] for i in range(R - 1))
    print("Overall monomial shift:", tuple(shift), "target after shift:", cap)
    product = ONE
    for factor in factors:
        product = multiply(product, factor, cap)
    return {u[-1] + shift[-1]: c for u, c in product.items() if u[:-1] == cap}


def audit():
    T = list(INITIAL)
    _, B = seed(T)
    require(len(set(NAMES)) == len(NAMES) == R, "Invalid initial generator labels")
    print("Ambient field: Q(" + ",".join(NAMES) + "); rank =", R)
    if R < 4:
        return "DOES-NOT-REFUTE"
    print("Initial triangulation in generator order:", T)
    print("Initial skew-symmetric integer exchange matrix:", B)
    P = polygon_variables()
    print("Polygon variables rebuilt:", len(P), "; all boundary edges equal 1")

    B = walk(T, [(1, 4), (1, 3), (6, 8)], P)
    fan = [(0, i) for i in range(2, N - 1)]
    require(set(T) == set(fan), "Did not reach the fan")
    path = [[B[T.index(h)][T.index(t)] for t in fan] for h in fan]
    require(all(abs(path[i][j]) == int(abs(i - j) == 1)
                for i in range(R) for j in range(R)), "Fan matrix is not a unit path")
    print(f"Type A_{R} certificate: matrix in fan order {fan}:", path)

    walk(T, [(0, i) for i in range(8, 2, -1)] + [(4, 9), (6, 9), (5, 9)], P)
    require(set(T) == set(TARGET) and set(POWERS) <= set(T), "Target cluster not certified")
    exponents = tuple(POWERS.get(h, 0) for h in TARGET)
    require(all(type(a) is int and a >= 0 for a in exponents), "Invalid cluster powers")
    print("Reached cluster (reordered):", TARGET, "; monomial powers:", exponents)

    s = extract_slice(P)
    lo, hi = min(s, default=0), max(s, default=0)

    def value(q):
        return s.get(q, 0)

    print("Fixed exponents", NAMES[:-1], "=", FIXED)
    print("z slice (q, coefficient), zero elsewhere:",
          [(q, value(q)) for q in range(lo, hi + 1)])
    peak = max(range(lo, hi + 1), key=value)
    unimodal = (all(value(q) <= value(q + 1) for q in range(lo, peak))
                and all(value(q) >= value(q + 1) for q in range(peak, hi)))
    print("Slice unimodal:", unimodal, "; first maximum in displayed range:", peak)
    bad = [q for q in range(lo, hi + 1) if value(q)**2 < value(q - 1) * value(q + 1)]
    print("Slice log-concave:", not bad)
    for q in bad:
        a, b, c = value(q - 1), value(q), value(q + 1)
        print(f"At q={q}: {b}^2 = {b*b} < {a*c} = {a}*{c}")
    if bad or not unimodal:
        return "REFUTES"
    raise Uncertified("The specified slice passes; other coordinate slices were not tested")


if __name__ == "__main__":
    try:
        verdict = audit()
    except Uncertified as exc:
        print("Reason:", exc)
        verdict = "UNDECIDED"
    print("VERDICT:", verdict)
```
