```python
from collections import defaultdict
from functools import cache
from itertools import combinations

V = 12
TEST = ((0, 2), (2, 6), (3, 5), (3, 6), (6, 8),
        (6, 9), (6, 10), (6, 11), (0, 6))
COMP = ((0, 5), (1, 4), (5, 7), (7, 9), (0, 4),
        (0, 7), (0, 9), (0, 10), (1, 3))
POWERS = {(0, 5): 14, (1, 4): 1, (5, 7): 2, (7, 9): 1}
SIDE = {(i, i + 1) for i in range(V - 1)} | {(0, V - 1)}
FAN = tuple((0, i) for i in range(2, V - 1))
n = len(TEST)
I = range(n)
ONE = {(0,) * n: 1}


class CertificateError(Exception):
    pass


def check(ok, reason):
    if not ok:
        raise CertificateError(reason)


def crosses(e, f):
    a, b = e
    c, d = f
    return a < c < b < d or c < a < d < b


def opposite_pairs(e, f):
    check(crosses(e, f), "Ptolemy diagonals do not cross")
    a, b, c, d = sorted(e + f)
    return (((a, b), (c, d)), ((a, d), (b, c)))


def matrix(t):
    pos = {e: k for k, e in enumerate(t)}
    check(len(t) == len(pos) == n == V - 3, "incorrect triangulation size")
    check(all(0 <= a < b < V and (a, b) not in SIDE for a, b in t),
          "invalid internal diagonal")
    check(not any(crosses(e, f) for e, f in combinations(t, 2)),
          "crossing seed diagonals")
    edges = SIDE | set(t)
    B = [[0] * n for _ in I]
    faces = 0
    for a, b, c in combinations(range(V), 3):
        cycle = ((a, b), (b, c), (a, c))
        if all(e in edges for e in cycle):
            faces += 1
            for e, f in zip(cycle, cycle[1:] + cycle[:1]):
                if e in pos and f in pos:
                    i, j = pos[e], pos[f]
                    B[i][j] += 1
                    B[j][i] -= 1
    check(faces == V - 2, "incorrect number of triangular faces")
    check(all(type(B[i][j]) is int and B[i][j] == -B[j][i]
              for i in I for j in I), "matrix is not skew-symmetric integral")
    return B


def mutated_matrix(B, k):
    return [[-B[i][j] if i == k or j == k else
             B[i][j] + max(B[i][k], 0) * max(B[k][j], 0)
             - max(-B[i][k], 0) * max(-B[k][j], 0)
             for j in I] for i in I]


def flip(t, k):
    a, b = t[k]
    edges = SIDE | set(t)
    new = tuple(v for v in range(V) if v not in (a, b)
                and (min(a, v), max(a, v)) in edges
                and (min(b, v), max(b, v)) in edges)
    check(len(new) == 2 and crosses(t[k], new), "invalid flip quadrilateral")
    return t[:k] + (new,) + t[k + 1:]


def to_fan(t):
    moves = []
    while set(t) != set(FAN):
        edges = SIDE | set(t)
        k = next((i for i, (a, b) in enumerate(t)
                  if a != 0 and (0, a) in edges and (0, b) in edges), None)
        check(k is not None, "cannot extend the fan")
        t = flip(t, k)
        moves.append(k)
    return t, moves


def align_fan_slots(start, goal):
    # Five alternating pentagon flips swap the slots of adjacent fan spokes.
    # All these mutations are replayed and checked below.
    slots = [start.index(e) for e in FAN]
    moves = []
    for i, e in enumerate(FAN):
        j = slots.index(goal.index(e))
        while j > i:
            a, b = slots[j - 1:j + 1]
            moves.extend((a, b, a, b, a))
            slots[j - 1], slots[j] = b, a
            j -= 1
    return moves


def mul(A, B):
    out = defaultdict(int)
    for u, a in A.items():
        for v, b in B.items():
            out[tuple(x + y for x, y in zip(u, v))] += a * b
    return dict(out)


@cache
def p(e):
    if e in SIDE:
        return ONE
    if e in TEST:
        return {tuple(int(d == e) for d in TEST): 1}
    k = next((i for i in I if crosses(e, TEST[i])), None)
    check(k is not None, f"no crossing test diagonal for {e}")
    # Resolve across a test diagonal: the numerator chords have fewer
    # crossings, and division by the test variable is an exponent shift.
    num = exchange_sum(opposite_pairs(e, TEST[k]))
    return {u[:k] + (u[k] - 1,) + u[k + 1:]: c for u, c in num.items()}


def exchange_sum(pairs):
    (a, b), (c, d) = pairs
    out = mul(p(a), p(b))
    for u, v in mul(p(c), p(d)).items():
        out[u] = out.get(u, 0) + v
    return out


def checked_move(t, B, k):
    u = flip(t, k)
    pairs = opposite_pairs(t[k], u[k])
    geometric = sorted(tuple(sorted(e for e in pair if e not in SIDE))
                       for pair in pairs)
    algebraic = sorted(tuple(sorted(t[i] for i in I
                                    for _ in range(max(0, sign * B[i][k]))))
                       for sign in (1, -1))
    check(geometric == algebraic, "not the coefficient-free exchange relation")
    rhs = exchange_sum(pairs)
    check(rhs and mul(p(t[k]), p(u[k])) == rhs, "Laurent exchange identity failed")
    C = matrix(u)
    check(C == mutated_matrix(B, k), "exchange matrix mutation failed")
    return u, C


def properties(tag, poly, labels):
    check(poly and all(len(u) == n and all(type(x) is int for x in u)
                       and type(c) is int and c > 0 for u, c in poly.items()),
          "invalid sparse Laurent expansion")
    total = 0
    failures = [0, 0]
    witnesses = [None, None]
    for j in I:
        groups = defaultdict(dict)
        for u, c in poly.items():
            groups[u[:j] + u[j + 1:]][u[j]] = c
        total += len(groups)
        for fixed, row in groups.items():
            lo, hi = min(row), max(row)
            a = [row.get(q, 0) for q in range(lo, hi + 1)]
            # The omitted tails are zero; identically zero slices pass both tests.
            k = next((i for i in range(1, len(a) - 1)
                      if a[i] ** 2 < a[i - 1] * a[i + 1]), None)
            if k is not None:
                failures[0] += 1
                if witnesses[0] is None:
                    witnesses[0] = (labels[j], fixed, (lo, hi), a,
                                    f"q={lo+k}: {a[k]**2} < {a[k-1]*a[k+1]}")
            down = next((i for i in range(len(a) - 1) if a[i] > a[i + 1]), None)
            if down is not None:
                up = next((i for i in range(down + 1, len(a) - 1)
                           if a[i] < a[i + 1]), None)
                if up is not None:
                    failures[1] += 1
                    if witnesses[1] is None:
                        witnesses[1] = (labels[j], fixed, (lo, hi), a,
                                        f"fall at q={lo+down}, later rise at q={lo+up}")
    print(f"{tag}: terms={len(poly)}, coefficient sum={sum(poly.values())}, "
          f"nonzero coordinate slices={total}")
    for prop, count, witness in zip(("log-concave", "unimodal"), failures, witnesses):
        print(f"{tag}: {prop}={count == 0}, failing slices={count}")
        if witness is not None:
            print("  witness (direction, other exponents in seed order, "
                  "inclusive q range, coefficients, failure):", witness)
    return failures[0] == 0, failures[1] == 0


def audit():
    check(n >= 4, "rank below four")
    B = matrix(TEST)
    matrix(COMP)
    print(f"rank={n} >= 4; both seeds triangulate the {V}-gon with {V-2} faces")
    print("Test seed in formal independent generators (a,b,c,d,e,f,g,h,s):", TEST)
    print("Comparison seed:", COMP)
    print("Test exchange matrix:", B)

    ft, forward = to_fan(TEST)
    fc, backward = to_fan(COMP)
    bridge = align_fan_slots(ft, fc)
    FB = matrix(ft)
    check(all(abs(FB[i][j]) == int(abs(ft[i][1] - ft[j][1]) == 1)
              for i in I for j in I), "fan matrix is not a single-arrow path")
    t = TEST
    for moves, target in ((forward, ft), (bridge, fc), (backward[::-1], COMP)):
        for k in moves:
            t, B = checked_move(t, B, k)
        check(t == target, "mutation path missed its ordered target")
    print("Reached fan path with arrows:",
          [(ft[i], ft[j]) for i in I for j in I if FB[i][j] == 1])
    print("Verified coefficient-free mutations (to fan, order fan, to comparison):",
          (len(forward), len(bridge), len(backward)))
    print("Type A verified. Each exchange is invertible in the changed variable, "
          "so the reached ordered clusters are bases of the same rational field.")

    check(set(POWERS) <= set(COMP)
          and all(type(k) is int and k >= 0 for k in POWERS.values()),
          "not a nonnegative monomial in the comparison cluster")
    degree = tuple(POWERS.get(e, 0) for e in COMP)
    print("Cluster monomial exponent vector in comparison seed:", degree)
    expansion = ONE
    for e, k in POWERS.items():
        factor = p(e)
        print(f"p{e}, multiplicity {k}, test (exponent, coefficient) terms:",
              sorted(factor.items()))
        for _ in range(k):
            expansion = mul(expansion, factor)

    test_flags = properties("test", expansion, tuple("abcdefghs"))
    comp_flags = properties("comparison", {degree: 1}, COMP)
    return test_flags != comp_flags


if __name__ == "__main__":
    try:
        refutes = audit()
    except CertificateError as error:
        print("Unverified certificate:", error)
        print("VERDICT: UNDECIDED")
    else:
        print("VERDICT: REFUTES" if refutes else "VERDICT: DOES-NOT-REFUTE")
```
