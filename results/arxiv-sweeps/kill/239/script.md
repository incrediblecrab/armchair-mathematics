```python
import time

START = time.monotonic()
HARD_STOP = START + 880
deadline = HARD_STOP - 40  # Reserve time for independent verification and output.

import sys
sys.dont_write_bytecode = True

import json
from functools import lru_cache
from heapq import nsmallest
from itertools import product
from math import comb, gcd


class TimeUp(Exception):
    pass


def tick():
    if time.monotonic() >= deadline:
        raise TimeUp


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


def blocks(n, gaps):
    # After subtracting the integral fixed-coordinate translation, a summand
    # has n-1 variable coordinates. Disjoint supports give Cartesian factors.
    # Strict reading: equal shifts are allowed and the choices are independent.
    # m independent copies of a convex K sum to m*K, not m lattice choices.
    result = []
    group = [(0, 1)]

    def finish():
        scale = 0
        for _, m in group:
            scale = gcd(scale, m)
        result.append((scale, tuple((s, m // scale) for s, m in group)))

    for gap in gaps:
        s, m = group[-1]
        if gap == 0:
            group[-1] = (s, m + 1)
        elif gap < n - 1:
            group.append((s + gap, 1))
        else:
            finish()
            group = [(0, 1)]
    finish()
    return result


def work_key(n, r, gaps):
    # Estimate the number of scalar DP entries over all dilations, plus a
    # degree-dependent charge for the exact polynomial operations.
    dimension = work = 0
    for _, group in blocks(n, gaps):
        d = n - 1 + group[-1][0]
        m = sum(k for _, k in group)
        dimension += d
        work += d * d + d * (d + 1) // 2 * m * ((1 << n) - n - 1)
    return (work + (dimension + 1) ** 3, n, r, gaps)


def remaining_keys(after):
    for n in range(2, 9):
        for r in range(2, 6):
            # product is an iterator; its input pools have at most 8 entries.
            for i, gaps in enumerate(product(range(n), repeat=r - 1)):
                if i % 128 == 0:
                    tick()
                key = work_key(n, r, gaps)
                if after is None or key > after:
                    yield key


def prefix_in_place(values):
    total = 0
    for i, value in enumerate(values):
        if i % 256 == 0:
            tick()
        total += value
        values[i] = total


@lru_cache(maxsize=512)
def newton_coefficients(n, group):
    # A translated simplex has coordinates b_k*q_k, with
    # t*m >= q_2 >= ... >= q_n >= 0. The q's are REAL, not integer.
    #
    # At a column of given total x, pack x into the active groups newest
    # first, up to their individual capacities t*m*b_k. This maximizes the
    # available next total: b_(k+1)/b_k = (n-k)/(k+1) decreases with k,
    # including ratio zero for an expiring group. A new group is free.
    #
    # This upper bound is attainable THROUGHOUT a path. A packed allocation
    # has a full prefix, at most one partial group, and an empty suffix.
    # Adding a new full group at the front and dropping an expired group at
    # the back preserves that shape. Thus packing ANY smaller next total
    # uses no more than each group's available normalized amount.
    b = [comb(n, k) for k in range(n + 1)] + [0]
    d = n - 1 + group[-1][0]
    links = []
    for j in range(d):
        tick()
        active = []
        for s, m in reversed(group):
            k = 2 + j - s
            if 2 <= k <= n:
                active.append((m, b[k], b[k + 1]))
        if j + 1 < d:
            new = sum(m * b[2] for s, m in group if s == j + 1)
            links.append((new, active))
        else:
            last_width = sum(m * a for m, a, _ in active)

    counts = [1]
    for t in range(1, d + 1):
        tick()
        suffix = [1] * (1 + t * last_width)
        for new, active in reversed(links):
            tick()
            prefix_in_place(suffix)
            current = []
            base = t * new
            for m, a, c in active:
                width = t * m * a
                if c == 0:
                    current.extend([suffix[base]] * width)
                else:
                    for lo in range(0, width, 256):
                        tick()
                        current.extend([
                            suffix[base + h * c // a]
                            for h in range(lo, min(lo + 256, width))
                        ])
                base += t * m * c
            current.append(suffix[base])
            suffix = current
        prefix_in_place(suffix)
        counts.append(suffix[-1])

    # The prefix-simplex vertices, hence all Minkowski-sum vertices, are
    # integral. Ehrhart is a polynomial of degree d: the successive simplex
    # vertex differences span every variable coordinate axis in this block.
    coeff = []
    while counts:
        tick()
        coeff.append(counts[0])
        counts = [y - x for x, y in zip(counts, counts[1:])]
    return tuple(coeff)


def search_polynomial(n, gaps):
    parts = blocks(n, gaps)
    D = sum(n - 1 + group[-1][0] for _, group in parts)
    L = [1] * (D + 1)
    for scale, group in parts:
        coeff = newton_coefficients(n, group)
        for t in range(D + 1):
            tick()
            u = scale * t
            L[t] *= sum(coeff[k] * comb(u, k)
                        for k in range(min(u + 1, len(coeff))))
    h = []
    for j in range(D + 1):
        tick()
        h.append(sum((-1) ** i * comb(D + 1, i) * L[j - i]
                     for i in range(j + 1)))
    require(h[0] == 1 and min(h) >= 0, "Invalid lattice h-star coefficients")
    return D, L, h


# Polynomials below are in ascending coefficient order. Positive rescaling
# is harmless in a Sturm chain; changing a remainder's sign arbitrarily is not.
def primitive(p):
    while p and p[-1] == 0:
        p.pop()
    g = 0
    for v in p:
        g = gcd(g, v)
    return [v // g for v in p] if g > 1 else p


def negative_remainder(a, b):
    a = a[:]
    while len(a) >= len(b):
        tick()
        g = gcd(a[-1], b[-1])
        u = abs(b[-1]) // g
        v = (a[-1] // g) * (1 if b[-1] > 0 else -1)
        if u != 1:
            a = [u * x for x in a]
        off = len(a) - len(b)
        for i, x in enumerate(b):
            a[off + i] -= v * x
        a = primitive(a)
    return [-x for x in a]


def exact_quotient(a, b):
    a = a[:]
    q = [0] * (len(a) - len(b) + 1)
    while len(a) >= len(b):
        tick()
        off = len(a) - len(b)
        q[off], rem = divmod(a[-1], b[-1])
        require(rem == 0, "Nonintegral primitive polynomial quotient")
        for i, x in enumerate(b):
            a[off + i] -= q[off] * x
        while a and not a[-1]:
            a.pop()
    require(not a, "Inexact square-free division")
    return q


def sturm(h):
    p = primitive(h[:])
    while len(p) > 1:
        tick()
        a = p
        b = primitive([i * p[i] for i in range(1, len(p))])
        prev_minus = prev_plus = changes_minus = changes_plus = 0
        while True:
            tick()
            plus = 1 if a[-1] > 0 else -1
            minus = -plus if (len(a) - 1) % 2 else plus
            changes_minus += prev_minus * minus < 0
            changes_plus += prev_plus * plus < 0
            prev_minus, prev_plus = minus, plus
            if not b:
                break
            a, b = b, negative_remainder(a, b)
        if len(a) == 1:  # p is square-free, so this chain already counts it.
            degree = len(p) - 1
            real = changes_minus - changes_plus
            require(0 <= real <= degree and (degree - real) % 2 == 0,
                    "Inconsistent Sturm count")
            return degree, real
        p = exact_quotient(p, a)  # a is the primitive gcd(p,p').
    return 0, 0


def definition_counts(n, r, shifts):
    # Independent verifier: neither the component factorization, interpolation,
    # nor the search transition formula is used. Bound ALL decompositions
    # from above, and certify membership from below with explicit summands.
    require(isinstance(n, int) and n >= 2 and r == len(shifts) and r >= 2
            and all(isinstance(s, int) for s in shifts)
            and shifts[0] == 0 and shifts == sorted(shifts), "Out-of-domain case")

    # Work in the full ambient coordinate list, subtracting only t times the
    # integral vector of fixed (1,n) contributions. This is a lattice bijection.
    cols = []
    for j in range(n + shifts[-1] + 1):
        tick()
        cols.append(tuple(comb(n, j - s) if 2 <= j - s <= n else 0
                          for s in shifts))
    D = sum(any(col) for col in cols)
    links = []
    for a, c in zip(cols, cols[1:]):
        tick()
        pairs = tuple(reversed(tuple(zip(a, c))))
        slopes = {(0, 1)} | {(ci, ai) for ai, ci in pairs if ai}
        # For any possible adjacent totals u,v and p/q >= 0:
        # q*v - p*u <= t * sum_i max(0, q*c_i - p*a_i).
        # This follows summand by summand from 0 <= next <= old <= t
        # on shared support, and from the box bounds at starts and ends.
        rules = [(p, q, sum(max(0, q * ci - p * ai) for ai, ci in pairs))
                 for p, q in slopes]
        links.append((pairs, rules, sum(c)))

    L = []
    for t in range(D + 1):
        tick()
        paths = [1] * (1 + t * sum(cols[0]))
        for pairs, rules, width in links:
            tick()
            upper = t * width
            diff = [0] * (upper + 2)
            total = 0
            for u, count in enumerate(paths):
                if u % 64 == 0:
                    tick()
                v = min((p * u + t * intercept) // q
                        for p, q, intercept in rules)
                require(0 <= v <= upper, "Invalid verification bound")

                # Construct each column's split from its total ALONE. Check
                # directly that these pieces obey the defining ratio constraints
                # for (u,v). For every smaller next total all its pieces only
                # decrease. Hence the same canonical splits glue along every
                # counted path, exhibiting r actual points of the dilated K.
                left, right = u, v
                for ai, ci in pairs:
                    x, y = min(left, t * ai), min(right, t * ci)
                    require(ai * y <= ci * x, "Summand ratio certificate failed")
                    left -= x
                    right -= y
                require(left == right == 0, "Incomplete summand certificate")
                total += count
                diff[v + 1] -= count
            diff.pop()
            for j in range(len(diff)):
                if j % 256 == 0:
                    tick()
                total += diff[j]
                diff[j] = total
            paths = diff
        L.append(sum(paths))  # Last column has width at most t*r.
    h = []
    for j in range(D + 1):
        tick()
        # Triangular inversion of L(t) = sum h_i * binom(D+t-i,D).
        h.append(L[j] - sum(x * comb(D + j - i, D) for i, x in enumerate(h)))
    return D, L, h


def bezout_root_counts(h):
    # Independent of Sturm: the Bezout matrix of p,p' represents
    # sum_alpha multiplicity(alpha) * [p(x)/(x-alpha)] * [p(y)/(y-alpha)].
    # Those polynomials are independent for distinct roots (partial fractions).
    # Each real root contributes one positive square; each conjugate pair
    # contributes one positive and one negative square over the reals.
    p = h[:]
    while p and p[-1] == 0:
        p.pop()
    d = len(p) - 1
    der = [i * p[i] for i in range(1, d + 1)] + [0]
    M = [[0] * d for _ in range(d)]
    for i in range(1, d + 1):
        tick()
        for j in range(i):
            v = p[i] * der[j] - der[i] * p[j]
            for k in range(i - j):
                M[i - 1 - k][j + k] += v

    rank = signature = 0
    while M:
        tick()
        size = len(M)
        k = next((i for i in range(size) if M[i][i]), None)
        if k is None:
            pair = next(((i, j) for i in range(size) for j in range(i)
                         if M[i][j]), None)
            if pair is None:
                break
            k, j = pair
            # e_k <- e_k + e_j by congruence creates a nonzero diagonal.
            for i in range(size):
                M[k][i] += M[j][i]
            for i in range(size):
                M[i][k] += M[i][j]
        M[0], M[k] = M[k], M[0]
        for row in M:
            row[0], row[k] = row[k], row[0]
        pivot = M[0][0]
        sign = 1 if pivot > 0 else -1
        rank += 1
        signature += sign
        # Positive integer multiple of the Schur complement.
        nxt = []
        g = 0
        for i in range(1, size):
            tick()
            row = [sign * (pivot * M[i][j] - M[i][0] * M[0][j])
                   for j in range(1, size)]
            for x in row:
                g = gcd(g, x)
            nxt.append(row)
        M = [[x // g for x in row] for row in nxt] if g > 1 else nxt
    return rank, signature


GRID = "2<=n<=8, 2<=r<=5, each of the r-1 ordered gaps in 0..n-1"


def coverage(last, count):
    if last is None:
        return "Empty range (0 completed cases)"
    if count == sum(n ** (r - 1) for n in range(2, 9) for r in range(2, 6)):
        return f"All {count} cases with {GRID}"
    return (f"{count} cases with {GRID} and lexicographic key "
            f"(W,n,r,gap_tuple) <= {last!r}; split the shifts at gaps n-1; "
            "in each block let d=n-1+last_shift-first_shift and let m be its "
            "number of copies divided by the gcd of its shift multiplicities; "
            "D=sum(d), W=(D+1)^3+sum(d^2+d*(d+1)/2*m*(2^n-n-1)) over blocks")


def main():
    global deadline
    last = active = witness = None
    count = 0
    verifying = False
    status = "none_found"
    note = "No counterexample was found in the completed range."
    try:
        while witness is None:
            tick()
            # Exact cheapest-estimate-first order without storing the grid.
            batch = nsmallest(192, remaining_keys(last))
            if not batch:
                break
            for key in batch:
                tick()
                _, n, r, gaps = key
                active = (n, r, gaps)
                D, L, h = search_polynomial(n, gaps)
                degree, real = sturm(h)
                if real < degree:
                    verifying = True
                    deadline = HARD_STOP
                    shifts = [0]
                    for gap in gaps:
                        shifts.append(shifts[-1] + gap)
                    direct = definition_counts(n, r, shifts)
                    require(direct == (D, L, h), "Independent lattice counts disagree")
                    require(bezout_root_counts(direct[2]) == (degree, real),
                            "Independent root counts disagree")
                    witness = {
                        "n": n, "r": r, "shifts": shifts, "dimension": D,
                        "L_at_0_through_D": L, "h_star_low_to_high": h,
                        "square_free_degree": degree, "distinct_real_roots": real,
                    }
                    status = "counterexample"
                    note = "Independent lattice counting and exact root counting confirm nonreal zeros."
                last = key
                count += 1
                if witness is not None:
                    break
    except TimeUp:
        if verifying:
            status = "error"
            note = f"Independent verification timed out at (n,r,gaps)={active!r}."
        else:
            note = "The search reached its wall-time cutoff without a verified counterexample."
    except Exception as exc:
        status = "error"
        witness = None
        note = f"Computation failed at (n,r,gaps)={active!r}: {type(exc).__name__}: {exc}."
    return {"status": status, "checked": coverage(last, count),
            "witness": witness, "note": note}


if __name__ == "__main__":
    print(json.dumps(main(), separators=(",", ":")), flush=True)
```
