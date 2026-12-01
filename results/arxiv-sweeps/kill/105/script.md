```python
import time

START = time.monotonic()
deadline = START + 840  # Reserve time for independent verification and shutdown.

import itertools
import json
from fractions import Fraction
from functools import lru_cache
from math import comb, factorial


class TimeUp(Exception):
    pass


def tick():
    if time.monotonic() >= deadline:
        raise TimeUp


def dot(x, y):
    return sum(a * b for a, b in zip(x, y))


def weights(n, cap):
    # Graded lexicographic order on fundamental-weight coordinates.
    def compositions(k, h):
        tick()
        if k == 1:
            yield (h,)
        else:
            for a in range(h + 1):
                tick()
                for tail in compositions(k - 1, h - a):
                    yield (a,) + tail

    for h in range(cap + 1):
        tick()
        yield from compositions(n, h)


def triples(n, old_cap, cap):
    # All five searched types have -1 in their Weyl group. Thus all irreps
    # are self-dual, and the multiplicity is the dimension of the invariants
    # in a triple tensor product, symmetric in all three weights at every t.
    for k, z in enumerate(weights(n, cap)):
        tick()
        if sum(z) <= old_cap:
            continue
        for j, y in enumerate(weights(n, sum(z))):
            tick()
            if j > k:
                break
            for i, x in enumerate(weights(n, sum(y))):
                tick()
                if i > j:
                    break
                yield x, y, z


def twice_inverse(A):
    n = len(A)
    M = [[Fraction(x) for x in row] + [Fraction(int(i == j)) for j in range(n)]
         for i, row in enumerate(A)]
    for j in range(n):
        tick()
        k = next(k for k in range(j, n) if M[k][j])
        M[k], M[j] = M[j], M[k]
        v = M[j][j]
        M[j] = [x / v for x in M[j]]
        for k in range(n):
            if k != j:
                v = M[k][j]
                M[k] = [x - v * y for x, y in zip(M[k], M[j])]
    out = [[2 * v for v in row[n:]] for row in M]
    if any(v.denominator != 1 for row in out for v in row):
        raise ArithmeticError("unexpected Cartan denominator")
    return tuple(tuple(map(int, row)) for row in out)


def make_engine(kind, n, degree):
    # A[i][j] = alpha_j(h_i); standard numbering, with the D4 fork at 2.
    A = [[2 if i == j else -int(abs(i - j) == 1) for j in range(n)]
         for i in range(n)]
    if kind == "B":
        A[-1][-2] = -2
    elif kind == "C":
        A[-2][-1] = -2
    else:
        A[-1][-2] = A[-2][-1] = 0
        A[-1][-3] = A[-3][-1] = -1
    cols = tuple(zip(*A))
    inv2 = twice_inverse(A)

    units = [tuple(int(i == j) for j in range(n)) for i in range(n)]
    roots = set(units)
    todo = list(units)
    while todo:
        tick()
        v = todo.pop()
        for i, row in enumerate(A):
            p = dot(row, v)
            if p < 0:
                u = v[:i] + (v[i] - p,) + v[i + 1:]
                if u not in roots:
                    roots.add(u)
                    todo.append(u)
    if len(roots) != degree + n:
        raise ArithmeticError("positive-root count disagrees with degree bound")

    center = int(n > 2)
    leaves = [i for i in range(n) if i != center]
    edges = {tuple(int(j == center or j == i) for j in range(n)) for i in leaves}
    if not edges <= roots:
        raise ArithmeticError("missing edge root")
    extra = sorted(roots - set(units) - edges, key=lambda u: (sum(u), u))

    def simplex(h):
        return comb(h + n - 1, n - 1) if h >= 0 else 0

    @lru_cache(maxsize=400000)
    def partition_cached(k, b):
        if not k:
            # After removing the other nonsimple roots, edge-root counts
            # have individual leaf bounds and their sum has a center bound.
            h = b[center]
            if n == 2:
                return 1 + min(h, b[1])
            a, c = b[0] + 1, b[2] + 1
            if n == 3:
                return simplex(h) - simplex(h - a) - simplex(h - c) + simplex(h - a - c)
            e = b[3] + 1
            return (simplex(h) - simplex(h - a) - simplex(h - c) - simplex(h - e)
                    + simplex(h - a - c) + simplex(h - a - e) + simplex(h - c - e)
                    - simplex(h - a - c - e))
        root = extra[k - 1]
        rest = tuple(x - y for x, y in zip(b, root))
        ans = partition(k - 1, b)
        if min(rest) >= 0:
            ans += partition(k, rest)
        return ans

    def partition(k, b):
        tick()
        if kind == "D":
            # Every D4 nonsimple root consumes at most one of each leaf per
            # center unit, and at most as many center units as leaf units.
            a, h, c, e = b
            h = min(h, a + c + e)
            a, c, e = min(a, h), min(c, h), min(e, h)
            # The first three extra roots each use a different pair of leaves.
            if k == 0 or k >= 3:
                a, c, e = sorted((a, c, e))
            b = (a, h, c, e)
        return partition_cached(k, b)

    def orbit(w, room, sign=1):
        # Stream exactly the Weyl terms whose defects fit in room. For a
        # regular weight, reflecting at its first negative Dynkin label gives
        # a unique parent; on the outward tree every defect only increases.
        tick()
        yield room, sign
        for i, u in enumerate(w):
            if not 0 < u <= room[i]:
                continue
            child = tuple(a - u * v for a, v in zip(w, cols[i]))
            if any(a < 0 for a in child[:i]):
                continue
            new_room = room[:i] + (room[i] - u,) + room[i + 1:]
            yield from orbit(child, new_room, -sign)

    def test(triple):
        tick()
        sc = [tuple(dot(row, w) for row in inv2) for w in triple]
        rooms = [tuple(a + b - c for a, b, c in
                       zip(sc[(i + 1) % 3], sc[(i + 2) % 3], sc[i]))
                 for i in range(3)]
        if any(min(v) < 0 for v in rooms):
            return None  # In this ordering even the dominant Steinberg term cannot fit.
        i = min(range(3), key=lambda j: sum(rooms[j]))
        room2 = rooms[i]
        lam, nu = triple[(i + 1) % 3], triple[(i + 2) % 3]

        def sample(t):
            tick()
            if any(t * v % 2 for v in room2):
                return 0  # Outside the root lattice at this stretch, not a rejected triple.
            room = tuple(t * v // 2 for v in room2)
            a = tuple(1 + t * v for v in lam)
            b = tuple(1 + t * v for v in nu)
            value = 0
            for rest, s in orbit(a, room):
                tick()
                for arg, u in orbit(b, rest):
                    tick()
                    value += s * u * partition(len(extra), arg)
            if value < 0:
                raise ArithmeticError("negative tensor multiplicity")
            return value

        # Use the supplied degree and period bounds. For B3 with odd total
        # spin label, odd stretches vanish; conservatively split the even
        # subsequence once more (its inputs at t=2s have integral orthogonal
        # coordinates). Identical constituents are merged before reporting.
        p = 4 if kind == "B" and n == 3 and sum(w[-1] for w in triple) % 2 else 2
        polys = []
        den = factorial(degree) * p ** degree
        for r in range(p):
            tick()
            start = r or p  # Strictly positive t, even for the zero residue.
            ys = [sample(start + j * p) for j in range(degree + 1)]
            basis = lagrange_numerators(degree, start, p)
            polys.append(tuple(dot(ys, col) for col in zip(*basis)))
        if any(c < 0 for row in polys for c in row):
            return p, den, polys
        return None

    return test, partition_cached.cache_clear


@lru_cache(maxsize=24)
def lagrange_numerators(d, start, step):
    # Common positive denominator step**d * d!. Variable is t, not its index.
    rows = []
    for i in range(d + 1):
        tick()
        f = [1]
        for j in range(d + 1):
            if j != i:
                x = start + j * step
                f = [a - x * b for a, b in zip([0] + f, f + [0])]
        s = (-1) ** (d - i) * comb(d, i)
        rows.append(tuple(s * a for a in f))
    return tuple(rows)


# Independent verifier: orthogonal coordinates, Freudenthal weight spaces,
# and direct extraction from the irreducible-character decomposition of the
# tensor product. No Cartan inversion, Kostant partitions or search orbit code.
def character_verifier(kind, n, triple):
    def weight2(w):
        out = [0] * n
        for j, a in enumerate(w):
            if kind == "B" and j == n - 1:
                v = [1] * n
            elif kind == "D" and j >= n - 2:
                v = [1] * (n - 1) + [1 if j == n - 1 else -1]
            else:
                v = [2] * (j + 1) + [0] * (n - 1 - j)
            out = [x + a * y for x, y in zip(out, v)]
        return tuple(out)

    lam, nu, mu = map(weight2, triple)
    roots = []
    for i in range(n):
        tick()
        if kind != "D":
            v = [0] * n
            v[i] = 2 if kind == "B" else 4
            roots.append(tuple(v))
        for j in range(i + 1, n):
            for sign in (-1, 1):
                v = [0] * n
                v[i], v[j] = 2, sign * 2
                roots.append(tuple(v))
    rho = tuple(sum(col) // 2 for col in zip(*roots))
    lengths = [dot(v, v) for v in roots]

    def dominant(q):
        v = sorted(map(abs, q), reverse=True)
        if kind == "D" and sum(x < 0 for x in q) % 2:
            v[-1] = -v[-1]
        return tuple(v)

    def below(high, q):
        v = [a - b for a, b in zip(high, q)]
        h = 0
        for x in v[:n - (2 if kind == "D" else 1)]:
            h += x
            if h < 0 or h % 2:
                return False
        h = sum(v)
        if h < 0 or h % (2 if kind == "B" else 4):
            return False
        if kind == "D":
            h -= 2 * v[-1]
            return h >= 0 and h % 4 == 0
        return True

    def direct(t):
        tick()
        high = tuple(t * a for a in lam)
        cap = dot(high, high)
        shifted_norm = sum((x + y) ** 2 for x, y in zip(high, rho))

        @lru_cache(maxsize=48000)
        def weight_space(q):
            tick()
            if q == high:
                return 1
            norm = dot(q, q)
            if norm > cap or not below(high, q):
                return 0
            den = shifted_norm - sum((x + y) ** 2 for x, y in zip(q, rho))
            if den <= 0:
                raise ArithmeticError("bad Freudenthal denominator")
            num = 0
            for a, aa in zip(roots, lengths):
                tick()
                qa = dot(q, a)
                k = 1
                while norm + 2 * k * qa + k * k * aa <= cap:
                    tick()
                    v = dominant(tuple(x + k * y for x, y in zip(q, a)))
                    num += 2 * (qa + k * aa) * weight_space(v)
                    k += 1
            ans, rem = divmod(num, den)
            if rem or ans < 0:
                raise ArithmeticError("invalid irreducible weight-space dimension")
            return ans

        # Multiply the tensor character by the Weyl denominator A_rho:
        # ch(V(t lambda)) A_(t nu+rho) = sum_eta multiplicity_eta A_(eta+rho).
        # The monomial t mu+rho occurs on the right ONLY for eta=t mu, with
        # coefficient +1. Compute its coefficient on the left by convolution.
        src = tuple(t * x + y for x, y in zip(nu, rho))
        dst = tuple(t * x + y for x, y in zip(mu, rho))
        total = 0
        try:
            for perm in itertools.permutations(range(n)):
                tick()
                inv = sum(perm[i] > perm[j] for i in range(n) for j in range(i + 1, n))
                for mask in range(1 << n):
                    tick()
                    neg = bin(mask).count("1")
                    if kind == "D" and neg % 2:
                        continue
                    v = tuple(dst[i] - (-src[j] if mask & (1 << i) else src[j])
                              for i, j in enumerate(perm))
                    total += (-1) ** (inv + neg) * weight_space(dominant(v))
        finally:
            weight_space.cache_clear()
        if total < 0:
            raise ArithmeticError("negative character-decomposition multiplicity")
        return total

    return direct


def verify(kind, n, d, triple, candidate):
    p, den, predicted = candidate
    direct = character_verifier(kind, n, triple)
    polys = []
    for r in range(p):
        tick()
        x = r or p
        # One additional direct value per class beyond those needed for uniqueness.
        diff = [direct(x + p * i) for i in range(d + 2)]
        f = [Fraction(0)] * (d + 1)
        basis = [Fraction(1)]
        for i in range(d + 1):
            tick()
            for j, a in enumerate(basis):
                f[j] += diff[0] * a
            diff = [b - a for a, b in zip(diff, diff[1:])]
            if i < d:
                new = [Fraction(0)] * (len(basis) + 1)
                for j, a in enumerate(basis):
                    a /= (i + 1) * p
                    new[j] -= (x + i * p) * a
                    new[j + 1] += a
                basis = new
        if diff != [0] or any(a * den != b for a, b in zip(f, predicted[r])):
            raise ArithmeticError("independent character verification disagrees")
        polys.append(f)

    # Strict reading: report the least period, not merely a working modulus.
    least = next(q for q in range(1, p + 1) if p % q == 0 and
                 all(polys[r] == polys[r % q] for r in range(p)))
    for r in range(least):
        for j, a in enumerate(polys[r]):
            if a < 0:
                return {
                    "type": kind, "rank": n, "numbering": "Bourbaki",
                    "lambda": triple[0], "nu": triple[1], "mu": triple[2],
                    "least_period": least, "residue": r, "power": j,
                    "coefficient": str(a),
                    "constituent_low_to_high": list(map(str, polys[r])),
                }
    raise ArithmeticError("no negative coefficient after verification")


def main():
    global deadline
    # No numerical classical frontier was reported, so disjointness from the
    # paper's examples cannot be certified. Prioritize cheap rank-two cases,
    # complete the proposed height-two search, then extend the larger ranks.
    degrees = {("B", 2): 2, ("C", 2): 2, ("B", 3): 6, ("C", 3): 6, ("D", 4): 8}
    counts = dict.fromkeys(degrees, 0)
    caps = dict.fromkeys(degrees, -1)
    stages = [(k, 2, 4) for k in "BC"] + [
        (k, n, cap) for cap in (2, 3) for k, n in degrees if n > 2
    ]
    status, witness = "none_found", None
    note = "The scheduled ranges were exhausted; the earlier classical examples have no specified frontier."
    verifying = False
    try:
        for kind, n, cap in stages:
            tick()
            key = kind, n
            d = degrees[key]
            test, clear = make_engine(kind, n, d)
            try:
                for triple in triples(n, caps[key], cap):
                    tick()
                    candidate = test(triple)
                    if candidate is not None:
                        verifying = True
                        deadline = START + 882
                        clear()
                        witness = verify(kind, n, d, triple, candidate)
                        status = "counterexample"
                        note = "Independent tensor-character decomposition verifies the negative ordinary-power coefficient."
                    counts[key] += 1
                    if witness is not None:
                        break
            finally:
                clear()
            if witness is not None:
                break
            if counts[key] != comb(comb(n + cap, n) + 2, 3):
                raise ArithmeticError("incomplete triple enumeration")
            caps[key] = cap
    except TimeUp:
        if verifying:
            status = "error"
            note = "The independent verification timed out, so the candidate is not reported."
        else:
            note = "The wall-time guard stopped the search, excluding any unfinished triple."
    except Exception as exc:
        status, witness = "error", None
        note = "Computation stopped with {}: {}.".format(type(exc).__name__, exc)

    checked = ("Complete prefixes of unordered dominant triples, including all their permutations; "
               "order weights by (sum of fundamental labels, label tuple), then order triples "
               "lexicographically by (largest, middle, smallest): "
               + "; ".join("{}{} first {}".format(k, n, counts[k, n]) for k, n in degrees))
    print(json.dumps(dict(status=status, checked=checked, witness=witness, note=note)))


if __name__ == "__main__":
    main()
```
