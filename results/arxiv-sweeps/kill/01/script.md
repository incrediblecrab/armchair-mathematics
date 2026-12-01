```python
import time

START = time.monotonic()
SEARCH_END = START + 875
VERIFY_END = START + 892

import json
from math import gcd


class TimeLimit(Exception):
    pass


def check_time(limit=SEARCH_END):
    if time.monotonic() >= limit:
        raise TimeLimit


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


def prime_power(q):
    p = 2
    while p * p <= q and q % p:
        p += 1
    if p * p > q:
        p = q
    n, k = q, 0
    while n % p == 0:
        n //= p
        k += 1
    return (p, k) if n == 1 else None


def bose_set(p, k):
    d = 2 * k
    n = p**d - 1
    q = p**k
    one = (1,) + (0,) * (d - 1)
    for code in range(1, n + 1):
        if code % p == 0:
            continue
        f, v = [], code
        for _ in range(d):
            v, digit = divmod(v, p)
            f.append(digit)

        # Multiply by T modulo the monic polynomial with lower coefficients f.
        powers, z = [], one
        for j in range(n):
            if j % 128 == 0:
                check_time()
            powers.append(z)
            top = z[-1]
            z = tuple((a - top * b) % p for a, b in zip((0,) + z[:-1], f))
            if z == one:
                break
        if len(powers) != n or z != one:
            continue

        # All nonzero elements are powers of T, proving this is a field.
        subfield = set(powers[::q + 1])
        subfield.add((0,) * d)
        line = {(a[0], (a[1] + 1) % p) + a[2:] for a in subfield}
        base = [j for j, a in enumerate(powers) if a in line]
        require(len(base) == q, "incorrect Bose set cardinality")
        return f + [1], base
    raise ArithmeticError("no primitive polynomial found")


def active_rows(q, order):
    # Coordinates are motions of marks 1,...,q-1; mark 0 stays fixed.
    rows = {((q - 2, -1),): None}  # Last mark cannot increase.
    old, left, right = 0, 0, 0
    for value, i, j in order:
        require(value > old, "repeated or nonpositive cut difference")
        if value == old + 1:
            a = {}
            for mark, c in ((j, 1), (i, -1), (right, -1), (left, 1)):
                if mark:
                    t = mark - 1
                    a[t] = a.get(t, 0) + c
            rows[tuple(sorted((t, c) for t, c in a.items() if c))] = None
        old, left, right = value, i, j
    return list(rows)


def dot(a, v):
    return sum(c * v[i] for i, c in a)


def cone_ray(rows, d):
    """Return a nonzero integer h with a.h >= 0 for every row, or None."""
    # Seek a nonnegative representation of b = -sum(weight[a] * a).
    # If a full real-column basis represents b, taking its scalar product
    # with a feasible h forces every a.h to vanish, hence h = 0.
    b = [0] * d
    for weight, a in enumerate(rows, 1):
        for i, c in a:
            b[i] -= weight * c

    # Phase I minimizes the sum of artificial variables. T stores
    # det * [B^-1 | B^-1 b], with det = abs(determinant(B)).
    T = []
    for i, v in enumerate(b):
        r = [0] * (d + 1)
        r[i], r[-1] = (1 if v >= 0 else -1), abs(v)
        T.append(r)
    basis = list(range(d))  # Artificial IDs precede real IDs.
    det, bland = 1, False

    while True:
        check_time()
        artificial = [r for label, r in zip(basis, T) if label < d]
        if not artificial:
            return None
        y = [sum(col) for col in zip(*artificial)][:-1]
        enter, best = None, 0
        for j, a in enumerate(rows):
            score = dot(a, y)
            if score > best:
                enter, best = j, score
                if bland:
                    break
        if enter is None:
            # No real column improves: -y is feasible. A nonempty sum of
            # distinct inverse-basis rows cannot vanish.
            g = 0
            for v in y:
                g = gcd(g, v)
            require(g != 0, "zero separating direction")
            return [(-v) // g for v in y]

        col = [dot(rows[enter], r) for r in T]
        leave = None
        for i, v in enumerate(col):
            if v <= 0:
                continue
            if leave is None:
                leave = i
            else:
                cmp = T[i][-1] * col[leave] - T[leave][-1] * v
                if cmp < 0 or (cmp == 0 and basis[i] < basis[leave]):
                    leave = i
        require(leave is not None, "unbounded phase-I descent")
        if T[leave][-1] == 0:
            bland = True  # Use Bland's rule thereafter to prevent cycling.

        pivot, r = col[leave], T[leave]
        for i, v in enumerate(col):
            if i != leave and not (v == 0 and pivot == det):
                # Cofactor update: the new absolute determinant is pivot.
                T[i] = [(pivot * x - v * z) // det for x, z in zip(T[i], r)]
        det = pivot
        basis[leave] = d + enter  # Departing artificials are discarded.


def comparison(x, order, ray):
    # Every feasible displacement satisfies the active rows. Conversely,
    # scale a cone ray down just enough to preserve all inactive margins.
    h = [0] + ray
    den = 1
    old_value = old_speed = 0
    for value, i, j in order:
        slack = value - old_value - 1
        speed = h[j] - h[i]
        loss = old_speed - speed
        if loss > 0:
            require(slack > 0, "direction violates an active margin")
            den = max(den, (loss + slack - 1) // slack)
        old_value, old_speed = value, speed
    return {"numerators": [den * a + v for a, v in zip(x, h)], "denominator": den}


def verify(w):
    # Reconstruct solely from the witness, using general polynomial
    # multiplication and Frobenius membership rather than the search tables.
    p, q = w["p"], w["q"]
    f = w["modulus_low_first"]
    theta = tuple(w["theta_low_first"])
    d, n, u = len(f) - 1, q * q - 1, w["unit"]
    require(p >= 2 and prime_power(p) == (p, 1), "nonprime characteristic")
    require(d >= 2 and d % 2 == 0 and p ** (d // 2) == q, "wrong field size")
    require(f[-1] == 1 and len(theta) == d, "invalid field encoding")
    require(all(0 <= v < p for v in list(theta) + f), "invalid coefficient")
    require(0 < u < n and gcd(u, n) == 1, "invalid multiplier")
    one = (1,) + (0,) * (d - 1)
    zero = (0,) * d

    def mul(a, b):
        t = [0] * (2 * d - 1)
        for i, v in enumerate(a):
            if v:
                for j, s in enumerate(b):
                    t[i + j] += v * s
        for i in range(len(t) - 1, d - 1, -1):
            v = t[i] % p
            if v:
                for j in range(d):
                    t[i - d + j] -= v * f[j]
        return tuple(v % p for v in t[:d])

    def power(a, e):
        z = one
        while e:
            if e & 1:
                z = mul(z, a)
            e //= 2
            if e:
                a = mul(a, a)
        return z

    seen, residues, z = set(), [], one
    for j in range(n):
        check_time(VERIFY_END)
        require(z != zero and z not in seen, "generator has short orbit")
        seen.add(z)
        t = tuple((a - b) % p for a, b in zip(z, theta))
        if power(t, q) == t:
            residues.append((u * j) % n)
        z = mul(z, theta)
    require(z == one and len(residues) == q, "invalid field orbit or Bose set")
    residues.sort()
    start = w["first_residue"]
    require(start in residues, "cut does not start at a residue")
    prev = residues[residues.index(start) - 1]
    gap = (start - prev) % n
    require(prev == w["preceding_residue"] and gap == w["gap"], "wrong cut endpoints")
    require(all((v - residues[i - 1]) % n <= gap for i, v in enumerate(residues)),
            "cut gap is not largest")
    x = sorted((v - start) % n for v in residues)
    require(x == w["cut_marks"], "cut marks do not reconstruct")

    y = w["comparison_marks"]["numerators"]
    den = w["comparison_marks"]["denominator"]
    require(den > 0 and len(y) == q and y[0] == 0, "invalid comparison marks")
    require(y[-1] <= den * x[-1] and y != [den * v for v in x],
            "comparison is longer or identical")
    pairs = []
    for i in range(q):
        for j in range(i + 1, q):
            check_time(VERIFY_END)
            dx, dy = x[j] - x[i], y[j] - y[i]
            require(dy >= den, "comparison difference below one")
            for ex, ey in pairs:
                if dx == ex or (dy - ey if dx > ex else ey - dy) < den:
                    raise ArithmeticError("indexed difference order or separation failed")
            pairs.append((dx, dy))


def search():
    done = []
    active, last, count = None, None, 0
    verifying = False

    def result(status, note, witness=None):
        checked = f"Exhausted prime powers {done}: all generators, units and largest-gap cuts up to translation"
        if active is not None:
            if last is None:
                checked += f"; q={active}: no cut completed"
            else:
                checked += (f"; q={active}, theta=T modulo {modulus} (low coefficients first) "
                            f"over F_{p}: all largest-gap cuts through (unit, first residue)={last} "
                            f"in ascending lexicographic order inclusive, {count} distinct mark lists")
        return {"status": status, "checked": checked, "witness": witness, "note": note}

    try:
        for q in range(2, 65):
            pk = prime_power(q)
            if pk is None:
                continue
            active, last, count = q, None, 0
            p, k = pk
            modulus, base = bose_set(p, k)
            n, seen = q * q - 1, set()

            # For any generator theta'=T^e, write theta'=a*T+b over F_q.
            # Then a != 0 and theta'+F_q = a*(T+F_q). Taking theta'-logs
            # translates the base exponents and multiplies them by e^-1.
            # All units are scanned, and translation disappears on cutting.
            for u in range(1, n):
                check_time()
                if gcd(u, n) != 1:
                    continue
                residues = sorted((u * j) % n for j in base)
                gaps = [(s - residues[i - 1]) % n for i, s in enumerate(residues)]
                largest = max(gaps)
                for i, start in enumerate(residues):
                    if gaps[i] != largest:
                        continue
                    check_time()
                    x = tuple((residues[(i + j) % q] - start) % n for j in range(q))
                    if x not in seen:
                        order = sorted((x[b] - x[a], a, b)
                                       for a in range(q) for b in range(a + 1, q))
                        ray = cone_ray(active_rows(q, order), q - 1)
                        if ray is not None:
                            w = {
                                "q": q, "p": p, "modulus_low_first": modulus,
                                "theta_low_first": [0, 1] + [0] * (2 * k - 2),
                                "unit": u, "preceding_residue": residues[i - 1],
                                "first_residue": start, "gap": largest,
                                "cut_marks": list(x), "comparison_marks": comparison(x, order, ray),
                            }
                            verifying = True
                            verify(w)
                            last, count = (u, start), count + 1
                            return result("counterexample",
                                          "Direct reconstruction confirms the cut and every comparison inequality.", w)
                        seen.add(x)
                        count += 1
                    last = (u, start)
            done.append(q)
            active = None
        return result("none_found", "Every normalized cut in the specified range passed the exact cone test.")
    except TimeLimit:
        if verifying:
            return result("error", "Independent witness verification did not finish before the cutoff.")
        return result("none_found", "The search stopped at its wall-time cutoff.")
    except Exception as exc:
        return result("error", f"The computation failed with {type(exc).__name__}: {exc}.")


if __name__ == "__main__":
    print(json.dumps(search(), separators=(",", ":")))
```
