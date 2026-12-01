```python
import time

START = time.monotonic()

import json
from collections import Counter
from functools import lru_cache
from math import comb, factorial


# Reserve time for independent verification if the last search case is a hit.
DEADLINE = START + 700
FINAL_DEADLINE = START + 890


class OutOfTime(Exception):
    pass


def tick():
    if time.monotonic() >= DEADLINE:
        raise OutOfTime


# Work in Z[s,t,q], s=A+C and t=AC. A dictionary key is (deg_s,deg_t);
# its value is a signed q-polynomial evaluated at B, with balanced digits.
#
# Why 320 bits suffice: sum of selected row degrees is <= 18+28 = 46.
# After clearing the row denominators below, the coefficient 1-norm of
# row m, even counting s with weight 2, is <= 16**m by the recurrence.
# Thus an uncleared-of-common-factors minor has norm <= 8! * 16**46.
# Its t-degree is <= 46. Dividing by up to 47 binomials, including one
# unsuccessful trial, amplifies the norm through t-degree 46 by at most
# binom(46+47,47), by the geometric series. The combined bound is < 2**293.
W = 320
B = 1 << W
MASK = B - 1
HALF = B >> 1
ONE = {(0, 0): 1}
RAW = []


def add(p, r, sign=1):
    out = p.copy()
    for key, v in r.items():
        z = out.get(key, 0) + sign * v
        if z:
            out[key] = z
        else:
            out.pop(key, None)
    return out


def mul(p, r):
    if not p or not r:
        return {}
    if p == ONE:
        return r
    if r == ONE:
        return p
    if len(p) > len(r):
        p, r = r, p
    out = {}
    for (i, j), a in p.items():
        tick()
        for (u, v), b in r.items():
            key = (i + u, j + v)
            out[key] = out.get(key, 0) + a * b
    return {k: v for k, v in out.items() if v}


def times_factor(p, k):
    return add(p, {(s, t + 1): v << (W * k) for (s, t), v in p.items()}, -1)


def divide_factor(p, k):
    # Synthetic division in t by 1-t*q**k, independently for each s-degree.
    tops = {}
    for s, t in p:
        tops[s] = max(tops.get(s, 0), t)
    out = {}
    for s, top in tops.items():
        tick()
        carry = 0
        for t in range(top + 1):
            carry = p.get((s, t), 0) + (carry << (W * k))
            if carry:
                if t == top:
                    return None
                out[s, t] = carry
    return out


def reduce_fraction(p, den):
    if not p:
        return {}, ()
    kept = []
    failed = None
    for k in sorted(den):
        if k != failed:
            quotient = divide_factor(p, k)
            if quotient is not None:
                p = quotient
                continue
            failed = k
        kept.append(k)
    return p, tuple(kept)


def precompute():
    # H_m = D_m*p_m, D_m = product_{i=1}^{m-1}(1-t*q**(2*i-1)).
    # D_0=D_1=1. For h=1 the apparent negative power cancels first.
    RAW.extend([{0: ONE}, {1: ONE}])
    for h in range(1, 16):
        tick()
        geom = sum(1 << (W * i) for i in range(h))
        v = {(0, 0): geom, (1, 0): geom << (W * (h - 1)),
             (0, 1): geom << (W * (2 * h - 2))}
        if h > 1:
            v = times_factor(v, h - 2)
        row = {d + 1: times_factor(p, 2 * h - 1) for d, p in RAW[h].items()}
        for d, p in RAW[h - 1].items():
            row[d] = add(row.get(d, {}), mul(v, p), -1)
        RAW.append(row)


@lru_cache(maxsize=None)
def entry(m, d):
    if m == d:
        return ONE, ()
    return reduce_fraction(RAW[m].get(d, {}), range(1, 2 * m - 2, 2))


def rows_of(lam):
    # Reverse both axes of the determinant, so both degree lists increase.
    return tuple(i + part for i, part in enumerate(reversed(lam)))


def parity_swaps(seq):
    return sum(a % 2 and b % 2 == 0
               for i, a in enumerate(seq) for b in seq[i + 1:])


def structure(lam):
    rows = rows_of(lam)
    cols = tuple(range(len(lam)))
    sign = (-1) ** ((parity_swaps(rows) + parity_swaps(cols)) % 2)
    blocks = []
    for parity in (0, 1):
        r = tuple(m for m in rows if m % 2 == parity)
        c = cols[parity::2]
        if len(r) != len(c) or any(m < d for m, d in zip(r, c)):
            return 0, ()
        start = 0
        for i, m in enumerate(r):
            if i + 1 == len(r) or m < c[i + 1]:
                # The upper-right rectangle is zero.
                if i != start or m != c[i]:
                    blocks.append((r[start:i + 1], c[start:i + 1]))
                start = i + 1
    return sign, tuple(blocks)


@lru_cache(maxsize=24)
def block_det(rows, cols):
    if len(rows) == 1:
        return entry(rows[0], cols[0])
    den = []
    dp = {0: ONE}
    for m in rows:
        entries = [entry(m, d) for d in cols]
        common = set(k for _, factors in entries for k in factors)
        den.extend(common)
        scaled = []
        for p, factors in entries:
            if p:
                for k in sorted(common.difference(factors)):
                    p = times_factor(p, k)
            scaled.append(p)
        nxt = {}
        for used, old in dp.items():
            for j, p in enumerate(scaled):
                bit = 1 << j
                if used & bit or not p:
                    continue
                sign = (-1) ** (bin(used >> (j + 1)).count("1") % 2)
                key = used | bit
                nxt[key] = add(nxt.get(key, {}), mul(old, p), sign)
        dp = nxt
    return reduce_fraction(dp.get((1 << len(cols)) - 1, {}), den)


def numerator(blocks):
    p, den = ONE, []
    for rows, cols in blocks:
        v, factors = block_det(rows, cols)
        if not v:
            return {}, ()
        p = mul(p, v)
        den.extend(factors)
    if len(blocks) == 1:
        return p, tuple(den)
    return reduce_fraction(p, den)


@lru_cache(maxsize=128)
def bias(length):
    return (((1 << (W * length)) - 1) // MASK) << (W - 1)


def opposite_terms(p, sign):
    ac = {}
    for (s, t), v in p.items():
        for j in range(s + 1):
            key = (t + j, t + s - j)
            ac[key] = ac.get(key, 0) + sign * comb(s, j) * v
    hits = {}
    for (a, c), v in ac.items():
        if not v:
            continue
        tick()
        b = bias(abs(v).bit_length() // W + 2)
        # Bias each digit: its high bit now tests its sign without borrowing.
        for polarity, bits in ((1, b & ~(b - v)), (-1, b & ~(b + v))):
            if bits and polarity not in hits:
                k = ((bits & -bits).bit_length() - 1) // W
                coeff = (((b + v) >> (W * k)) & MASK) - HALF
                hits[polarity] = (a, c, k, coeff)
        if len(hits) == 2:
            return hits[1], hits[-1]
    return None


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


def verify(lam, packed, sign, den, hits):
    # Independent deterministic identity test. Evaluate the ORIGINAL p
    # recurrence and full determinant in a prime field on an entire grid,
    # not at random points. Degree and height bounds lift equality to Z.
    prime = (1 << 521) - 1
    rows = rows_of(lam)
    n = len(rows)
    mmax = max(rows)
    terms = []
    for (s, t), z in packed.items():
        z *= sign
        k = 0
        while z:
            digit = z % B
            if digit >= HALF:
                digit -= B
            if digit:
                terms.append((s, t, k, digit))
            z = (z - digit) // B
            k += 1
    for a, c, k, expected in hits:
        actual = sum(v * comb(s, a - t) for s, t, j, v in terms
                     if j == k and 0 <= a - t <= s and a + c == s + 2 * t)
        require(actual == expected, "monomial verification failed")
    require(hits[0][3] > 0 > hits[1][3], "sign verification failed")

    full = Counter(k for m in rows for k in range(1, 2 * m - 2, 2))
    remaining = full.copy()
    remaining.subtract(den)
    require(all(v >= 0 for v in remaining.values()), "invalid denominator")
    # At t=q**(-k) the remainder must not vanish identically. This also
    # tests coprimality in A,C,q: A+q**(-k)/A is transcendental over Q(q).
    for k in set(den):
        rem = {}
        for s, t, j, v in terms:
            key = (s, j - k * t)
            rem[key] = rem.get(key, 0) + v
        require(any(rem.values()), "uncancelled denominator factor")

    # Test U - P*(D/Q), where D is the full product of row denominators
    # and U=D*det. Each coefficient of this difference has magnitude < prime.
    height = factorial(n) * 16 ** sum(rows)
    height += sum(abs(v) for _, _, _, v in terms) << sum(remaining.values())
    require(height < prime, "insufficient verification modulus")
    sd = max(sum(lam) // 2, max(s for s, _, _, _ in terms))
    td = max(sum(full.values()), max(t for _, t, _, _ in terms)
             + sum(remaining.values()))
    qd = max(sum(max(0, m - 1) ** 2 for m in rows),
             max(j for _, _, j, _ in terms) + sum(k * v for k, v in remaining.items()))
    # The raw row has t-degree <= max(0,m-1), q-degree <= max(0,m-1)^2.
    # An entry with x-degree d uses exactly (m-d)/2 recurrence weights,
    # each linear in s, so the determinant has s-degree <= |lambda|/2.

    # Laplace expansion of every reachable leading-row minor, with no
    # parity permutation, symbolic cancellation, or block factorization.
    plan = []
    reachable = {0}
    for mask in range(1, 1 << n):
        i = bin(mask).count("1") - 1
        m = rows[i]
        ops = []
        for d in range(n):
            prev = mask ^ (1 << d)
            if (mask & (1 << d) and prev in reachable and m >= d
                    and (m - d) % 2 == 0):
                sg = (-1) ** (bin(mask >> (d + 1)).count("1") % 2)
                ops.append((prev, d, sg))
        if ops:
            plan.append((mask, m, ops))
            reachable.add(mask)

    def horner(coeffs, x):
        v = 0
        for coeff in reversed(coeffs):
            v = v * x + coeff
        return v % prime

    for q in range(2, qd + 3):
        tick()
        powers = [1]
        for _ in range(max(qd, 2 * mmax)):
            powers.append(powers[-1] * q % prime)
        ps = [[0] * (td + 1) for _ in range(sd + 1)]
        for s, t, k, v in terms:
            ps[s][t] += v * powers[k]
        geoms = [sum(powers[:h]) % prime for h in range(mmax)]
        for t in range(td + 1):
            tick()
            fac = {k: (1 - t * powers[k]) % prime
                   for k in range(1, 2 * mmax - 2, 2)}
            require(all(fac.values()), "verification grid contains a pole")
            inv = {k: pow(v, -1, prime) for k, v in fac.items()}
            qval = 1
            for k in den:
                qval = qval * fac[k] % prime
            linear = []
            for h in range(1, mmax):
                g = geoms[h] * inv[2 * h - 1] % prime
                if h > 1:
                    g = g * (1 - t * powers[h - 2]) * inv[2 * h - 3] % prime
                linear.append((g * (1 + t * powers[2 * h - 2]) % prime,
                               g * powers[h - 1] % prime))
            target = [horner(row, t) for row in ps]
            for s in range(sd + 1):
                # Keeping x-degrees < n is exact: multiplying by x never
                # moves a discarded coefficient back into the retained range.
                polys = [[1] + [0] * (n - 1), [int(d == 1) for d in range(n)]]
                for base, slope in linear:
                    b = (base + slope * s) % prime
                    left, right = polys[-2:]
                    polys.append([((right[d - 1] if d else 0) - b * left[d]) % prime
                                  for d in range(n)])
                vals = [0] * (1 << n)
                vals[0] = 1
                for mask, m, ops in plan:
                    vals[mask] = sum(sg * vals[prev] * polys[m][d]
                                     for prev, d, sg in ops) % prime
                require(vals[-1] * qval % prime == horner(target, s),
                        "direct determinant verification failed")
    # Every grid dimension has more distinct points than its degree bound.


def partitions(n, cap=9, budget=18):
    if n == 0:
        yield ()
    else:
        for i in range(min(cap, budget) + 1):
            for rest in partitions(n - 1, i, budget - i):
                yield (i,) + rest


DOMAIN = "1<=n<=8, lambda_1<=9, |lambda|<=18, and (n>6 or lambda_1>6)"


def coverage(done, total):
    if not done:
        return "No cases completed."
    if len(done) == total:
        return "All %d weakly decreasing nonnegative tuples satisfying %s." % (total, DOMAIN)
    ranges = []
    for i in sorted(done):
        if ranges and i == ranges[-1][1] + 1:
            ranges[-1][1] = i
        else:
            ranges.append([i, i])
    indices = ",".join(str(a) if a == b else "%d-%d" % (a, b) for a, b in ranges)
    return ("Among weakly decreasing nonnegative tuples satisfying %s, ordered by "
            "increasing n then ascending lexicographic tuple, completed 1-based "
            "indices (inclusive): %s." % (DOMAIN, indices))


def run():
    global DEADLINE
    done = set()
    total = 0
    verifying = False
    witness = None
    status = "none_found"
    note = "No mixed signs occur in the normalized numerators of the completed cases."
    try:
        cases = []
        for n in range(1, 9):
            for lam in partitions(n):
                if n <= 6 and lam[0] <= 6:
                    continue
                total += 1
                sign, blocks = structure(lam)
                if not sign:
                    done.add(total)
                    continue
                # Structural zeros first; then estimate determinant work from
                # block sizes, degrees, and number of recurrence weights.
                cost = sum(factorial(len(r)) * (1 + sum(r)) ** 2
                           * (1 + (sum(r) - sum(c)) // 2) ** 2 for r, c in blocks)
                cases.append((cost, sum(lam), total, lam, sign, blocks))
        precompute()
        for _, _, idx, lam, sign, blocks in sorted(cases):
            tick()
            p, den = numerator(blocks)
            # All possible denominator factors are primitive irreducibles
            # 1-AC*q**k with constant term 1. Their exact divisions preserve
            # integrality, so mixed signs are the only possible obstruction.
            hits = opposite_terms(p, sign)
            if hits:
                verifying = True
                DEADLINE = FINAL_DEADLINE
                verify(lam, p, sign, den, hits)
                witness = {"n": len(lam), "lambda": list(lam),
                           "variables": ["A", "C", "q"],
                           "terms": [{"powers": [a, c, k], "coefficient": v}
                                     for a, c, k, v in hits]}
                status = "counterexample"
                note = "The directly verified reduced numerator contains both displayed signs."
                done.add(idx)
                break
            done.add(idx)
    except OutOfTime:
        if verifying:
            status = "error"
            note = "Independent verification did not finish within the time budget."
        else:
            note = "The search time budget expired without a counterexample in the completed cases."
    except Exception as exc:
        status = "error"
        witness = None
        note = "Computation stopped on %s: %s." % (type(exc).__name__, str(exc).rstrip("."))
    return {"status": status, "checked": coverage(done, total), "witness": witness, "note": note}


if __name__ == "__main__":
    print(json.dumps(run(), separators=(",", ":")))
```
