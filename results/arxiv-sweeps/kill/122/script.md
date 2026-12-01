```python
from time import monotonic

START = monotonic()
DEADLINE = START + 840  # Reserve time for independent verification and shutdown.

import json
from fractions import Fraction
from functools import lru_cache, reduce
from itertools import combinations, product
from math import gcd

MAX_N = 24


class TimeLimit(Exception):
    pass


def tick():
    if monotonic() >= DEADLINE:
        raise TimeLimit


# Strict reading: both label orders are weak, child positions are ordered,
# equal-label copies are indistinguishable, and the root and leaves count.
# A vertex class is 2 * depth_parity + child_count_parity.
UNIT = ((1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1))


def convolve_into(out, left, right):
    for (a, b, c, d), x in left.items():
        tick()
        for (e, f, g, h), y in right.items():
            tick()
            key = (a + e, b + f, c + g, d + h)
            out[key] = out.get(key, 0) + x * y


@lru_cache(maxsize=128)
def at_one_vertex(t, k):
    """Count the vertex itself and an appended ordered forest of k new vertices."""
    if k == 0:
        return {UNIT[t]: 1}
    out = {}
    child = (t & 2) ^ 2
    for j in range(k):
        tick()
        # The last new child flips the parent's parity. Its subtree has k-j
        # vertices; the preceding new trees together have j.
        convolve_into(out, at_one_vertex(t ^ 1, j),
                      at_one_vertex(child, k - j - 1))
    return out


@lru_cache(maxsize=384)
def graft(counts, k):
    """Distribute k equal-label vertices among fixed, distinguishable old positions."""
    if k == 0:
        return {counts: 1}
    if sum(counts) == 1:
        return at_one_vertex(counts.index(1), k)
    out = {}
    if k == 1:
        for t, number in enumerate(counts):
            if number:
                v = list(counts)
                v[t] -= 1
                v[t ^ 1] += 1
                v[(t & 2) ^ 2] += 1
                key = tuple(v)
                out[key] = out.get(key, 0) + number
        return out

    t = next(i for i, x in enumerate(counts) if x)
    rest = list(counts)
    rest[t] -= 1
    rest = tuple(rest)
    # Split off one fixed position, not a choice of one among counts[t].
    for j in range(k + 1):
        tick()
        convolve_into(out, at_one_vertex(t, j), graft(rest, k - j))
    return out


@lru_cache(maxsize=128)
def inventory(mults):
    if not mults:
        return {UNIT[0]: 1}
    out = {}
    # Deleting the largest label uniquely recovers the old ordered tree
    # and the appended forest at each old vertex.
    for old, x in inventory(mults[:-1]).items():
        tick()
        for new, y in graft(old, mults[-1]).items():
            tick()
            out[new] = out.get(new, 0) + x * y
    return out


def trim(p):
    n = len(p)
    while n and p[n - 1] == 0:
        tick()
        n -= 1
    return tuple(p[:n])


def primitive(p):
    p = trim(p)
    if not p:
        return ()
    g = reduce(gcd, p, 0)
    return tuple(x // g for x in p)


def remainder(a, b):
    # Positive scaling preserves the signs required by Sturm's theorem.
    while len(a) >= len(b):
        tick()
        shift = len(a) - len(b)
        lead = b[-1]
        factor = a[-1] if lead > 0 else -a[-1]
        v = [abs(lead) * x for x in a]
        for j, x in enumerate(b):
            v[shift + j] -= factor * x
        a = primitive(v)
    return a


def sturm(p):
    a = p
    b = primitive([j * p[j] for j in range(1, len(p))])
    chain = [a]
    while b:
        tick()
        chain.append(b)
        a, b = b, tuple(-x for x in remainder(a, b))
    return chain


def exact_quotient(a, b):
    v = list(a)
    q = [0] * (len(a) - len(b) + 1)
    for k in reversed(range(len(q))):
        tick()
        q[k], r = divmod(v[k + len(b) - 1], b[-1])
        if r:
            raise ArithmeticError("nonintegral primitive polynomial quotient")
        for j, x in enumerate(b):
            v[k + j] -= q[k] * x
    if any(v):
        raise ArithmeticError("nonzero remainder in exact division")
    return primitive(q)


@lru_cache(maxsize=512)
def root_counts(p):
    if len(p) == 2:
        return 1, 1
    chain = sturm(p)
    g = chain[-1]  # Primitive gcd, up to sign.
    if len(g) > 1:
        p = exact_quotient(p, g)
        chain = sturm(p)

    def variations(minus_infinity):
        signs = [(q[-1] < 0) ^ (minus_infinity and len(q) % 2 == 0)
                 for q in chain]
        return sum(a != b for a, b in zip(signs, signs[1:]))

    return len(p) - 1, variations(True) - variations(False)


# Independent recount directly from the order conditions, without grafting
# or using the primary inventory. In a nonempty ordered forest, the first
# root must have the minimum label. Its child forest and the remaining
# sibling forest split the remaining multiset uniquely. Conversely every
# such split and pair of forests satisfies both weak inequalities.
@lru_cache(maxsize=384)
def direct_forest(mults):
    if not mults:
        return {(0, 0, 0): 1}
    rem = (mults[0] - 1,) + mults[1:]
    out = {}
    # product streams allocations; its input pools have linear total size.
    for take in product(*(range(x + 1) for x in rem)):
        tick()
        # Removing unused label names preserves order, not multiplicities.
        children = direct_forest(tuple(x for x in take if x))
        siblings = direct_forest(tuple(x - y for x, y in zip(rem, take) if x > y))
        # Keys: even-degree counts at the roots' depth parity and the
        # opposite parity, followed by the parity of the number of roots.
        for (a, b, u), x in children.items():
            tick()
            for (c, d, v), y in siblings.items():
                tick()
                key = (b + (1 - u) + c, a + d, 1 - v)
                out[key] = out.get(key, 0) + x * y
    return out


def direct_slice(mults, i):
    p = [0] * (sum(mults) // 2 + 1)
    for (same, opposite, parity), number in direct_forest(mults).items():
        tick()
        # The forest roots are at depth one; attach them all to root 0.
        ee = opposite + (1 - parity)
        if ee // 2 == i:
            p[same // 2] += number
    return trim(p)


def hermite_counts(p):
    """Independent certificate: Hermite rank and signature count distinct roots."""
    d = len(p) - 1
    # Scale roots by the leading coefficient to obtain a monic integer
    # polynomial, then compute its power sums by Newton's identities.
    c = [1] + [p[d - j] * p[d] ** (j - 1) for j in range(1, d + 1)]
    s = [d]
    for k in range(1, 2 * d - 1):
        tick()
        v = sum(c[j] * s[k - j] for j in range(1, min(k - 1, d) + 1))
        s.append(-v - (k * c[k] if k <= d else 0))
    h = [[Fraction(s[i + j]) for j in range(d)] for i in range(d)]

    # The form sums f(z)^2 over roots with multiplicity. By interpolation,
    # each distinct real root contributes one positive direction, and each
    # conjugate pair one positive and one negative direction.
    rank = signature = 0
    while h:
        tick()
        indices = range(len(h))
        k = next((i for i in indices if h[i][i]), None)
        if k is None:
            pair = next(((i, j) for i in indices for j in range(i)
                         if h[i][j]), None)
            if pair is None:
                break
            k, j = pair
            # Congruence e_k <- e_k + e_j creates a nonzero diagonal pivot.
            for i in indices:
                h[k][i] += h[j][i]
            for i in indices:
                h[i][k] += h[i][j]
        pivot = h[k][k]
        rank += 1
        signature += 1 if pivot > 0 else -1
        rest = [i for i in indices if i != k]
        h = [[h[i][j] - h[i][k] * h[k][j] / pivot for j in rest]
             for i in rest]
    return rank, signature


def run():
    global DEADLINE
    full, n, done = 0, 1, 0
    current, through = None, -1
    verifying = False

    def report(status, witness, note):
        span = (f"All positive compositions of every total from 1 through {full}"
                if full else "No complete total sizes")
        if n > full:
            span += (f"; the first {done} complete compositions of total {n} "
                     "by increasing length, then lexicographic internal cut positions")
        if current is not None and through >= 0:
            span += f"; composition {list(current)} for 0 <= i <= {through}"
        return {"status": status, "checked": span, "witness": witness, "note": note}

    try:
        # No Schett-slice range was reported. Start at size one, not five.
        # Histograms have polynomially many keys at each size; all memo
        # tables are capped independently of the number of compositions.
        for n in range(1, MAX_N + 1):
            tick()
            done = 0
            for m in range(1, n + 1):
                tick()
                for cuts in combinations(range(1, n), m - 1):
                    tick()
                    current = tuple(b - a for a, b in zip((0,) + cuts, cuts + (n,)))
                    through = -1
                    slices = {}
                    for (ee, _, oe, _odd), number in inventory(current).items():
                        tick()
                        i, j = ee // 2, oe // 2
                        if i not in slices:
                            slices[i] = [0] * (n // 2 + 1)
                        slices[i][j] += number

                    # Larger i give the zero polynomial since there are n+1
                    # vertices. Nonzero constants have no zeros.
                    for i in range((n + 1) // 2 + 1):
                        tick()
                        p = trim(slices.get(i, ()))
                        if len(p) > 1:
                            degree, real = root_counts(primitive(p))
                            if not (0 <= real <= degree) or (degree - real) % 2:
                                raise ArithmeticError("inconsistent Sturm count")
                            if real < degree:
                                verifying = True
                                DEADLINE = START + 885
                                q = direct_slice(current, i)
                                if q != p:
                                    raise ArithmeticError("independent slice recount disagrees")
                                if hermite_counts(q) != (degree, real):
                                    raise ArithmeticError("independent root count disagrees")
                                through = i
                                return report("counterexample", {
                                    "multiplicities": list(current),
                                    "i": i,
                                    "S_coefficients_ascending": list(q),
                                    "square_free_degree": degree,
                                    "distinct_real_roots": real,
                                }, "The independently recounted slice has a certified nonreal conjugate pair.")
                        through = i
                    done += 1
                    current = None
            full = n
        return report("none_found", None, "Every nonzero slice in the stated range passed.")
    except TimeLimit:
        if verifying:
            return report("error", None, "Independent verification did not finish before its deadline.")
        return report("none_found", None, "The search reached its time cutoff without a counterexample in the stated range.")
    except Exception as exc:
        return report("error", None, f"Computation stopped with {type(exc).__name__}: {exc}.")


if __name__ == "__main__":
    print(json.dumps(run(), separators=(",", ":")))
```
