```python
import time
from fractions import Fraction
from itertools import combinations
from math import gcd
import json

DEADLINE = time.monotonic() + 875
MAX_P = 101


class TimeLimit(Exception):
    pass


def check_time():
    if time.monotonic() >= DEADLINE:
        raise TimeLimit


def cases():
    for p in range(3, MAX_P + 1, 2):
        check_time()
        if any(p % q == 0 for q in range(2, p)):
            continue
        n = p - 1
        modulus = p * n
        for g in range(2, p):
            powers = [pow(g, i, p) for i in range(n)]
            if len(set(powers)) != n:
                continue
            # i + n*k is i modulo n and i-k modulo p.
            base = [i + n * ((i - v) % p) for i, v in enumerate(powers)]
            for u in range(1, modulus):
                check_time()
                if gcd(u, modulus) != 1:
                    continue
                residues = sorted(u * a % modulus for a in base)
                gaps = [(a - residues[k - 1]) % modulus
                        for k, a in enumerate(residues)]
                largest = max(gaps)
                for start, gap in zip(residues, gaps):
                    if gap == largest:
                        cut = tuple(sorted((a - start) % modulus for a in residues))
                        yield (p, g, u, start), cut


def intersection(active):
    """Solve a square system of tight constraints; skip singular systems."""
    d = len(active)
    a = [[Fraction(v) for v in row] + [Fraction(rhs)] for row, rhs in active]
    for k in range(d):
        check_time()
        pivot = next((i for i in range(k, d) if a[i][k]), None)
        if pivot is None:
            return None
        a[k], a[pivot] = a[pivot], a[k]
        scale = a[k][k]
        a[k] = [v / scale for v in a[k]]
        for i in range(d):
            if i != k and a[i][k]:
                scale = a[i][k]
                a[i] = [v - scale * w for v, w in zip(a[i], a[k])]
    return tuple(row[-1] for row in a)


def alternative(cut):
    d = len(cut) - 1
    order = sorted((cut[j] - cut[i], i, j)
                   for j in range(1, d + 1) for i in range(j))
    constraints = []
    previous = [0] * d
    previous_value = 0
    for value, i, j in order:
        if value <= previous_value:
            raise ValueError("cut does not have distinct positive differences")
        row = [0] * d
        row[j - 1] = 1
        if i:
            row[i - 1] = -1
        constraints.append((tuple(a - b for a, b in zip(row, previous)), 1))
        previous, previous_value = row, value
    constraints.append(((0,) * (d - 1) + (-1,), -cut[-1]))
    constraints = tuple(dict.fromkeys(constraints))

    # The cut is feasible, and every feasible coordinate lies in [0, L].
    # Each coordinate extremum is attained at a vertex, specified by d
    # independent tight rows even if the polytope is lower-dimensional.
    ref = tuple(map(Fraction, cut[1:]))
    low, high = [ref] * d, [ref] * d
    saw_vertex = False
    for active in combinations(constraints, d):
        check_time()
        x = intersection(active)
        if x is None:
            continue
        if any(sum(a * v for a, v in zip(row, x) if a) < rhs
               for row, rhs in constraints):
            continue
        saw_vertex = True
        for k, v in enumerate(x):
            if v < low[k][k]:
                low[k] = x
            if v > high[k][k]:
                high[k] = x
    if not saw_vertex:
        raise ArithmeticError("no vertex found for a nonempty bounded polytope")

    # Prefer a shortest witness; also detect nonuniqueness at equal length.
    return next((x for x in [low[-1]] + low + high if x != ref), None)


def verify(w):
    def require(ok, reason):
        if not ok:
            raise ValueError("independent verification failed: " + reason)

    p, g, u, start = (w[k] for k in ("p", "g", "multiplier", "cut_start"))
    require(p >= 3 and p % 2 == 1 and all(p % q for q in range(2, p)), "prime")
    n, modulus = p - 1, p * (p - 1)
    require(1 <= g < p and {pow(g, i, p) for i in range(n)} == set(range(1, p)),
            "generator")
    require(1 <= u < modulus and gcd(u, modulus) == 1, "unit")
    require(0 <= start < modulus, "cut start")

    # Rebuild by scanning the defining congruences, not by the CRT formula.
    cut = sorted((u * a - start) % modulus for a in range(modulus)
                 if a % p == pow(g, a % n, p))
    require(len(cut) == n and cut == w["cut"] and cut[0] == 0, "normalized cut")
    require(all(b - a <= modulus - cut[-1] for a, b in zip(cut, cut[1:])),
            "removed gap is not largest")

    r = list(map(Fraction, w["ruler"]))
    require(len(r) == n and r[0] == 0 and r[-1] <= cut[-1] and r != cut,
            "ruler endpoints, length, or distinctness")
    # Compare every pair directly without using the search's constraint rows.
    seen = []
    for j in range(1, n):
        for i in range(j):
            check_time()
            a, b = cut[j] - cut[i], r[j] - r[i]
            require(b >= 1, "positive difference below one")
            for old_a, old_b in seen:
                delta = b - old_b
                require(abs(delta) >= 1 and (a - old_a) * delta > 0,
                        "difference separation or indexed order")
            seen.append((a, b))


def main():
    result = {
        "status": "none_found",
        "checked": "No complete cuts.",
        "witness": None,
        "note": "The search exhausted the specified prime range."
    }
    try:
        for count, (key, cut) in enumerate(cases(), 1):
            x = alternative(cut)
            if x is not None:
                p, g, u, start = key
                witness = {
                    "p": p, "g": g, "multiplier": u, "cut_start": start,
                    "cut": list(cut),
                    "ruler": [0] + [v.numerator if v.denominator == 1 else str(v)
                                    for v in x]
                }
                verify(witness)
                result.update(status="counterexample", witness=witness,
                              note="Direct verification confirms a distinct feasible ruler of no greater length.")
            result["checked"] = (
                f"All {count} admissible (p,g,u,start) tuples in lexicographic order "
                f"through {key} inclusive: odd primes 3..{MAX_P}, generators 1<=g<p, "
                "units 1<=u<p(p-1), and least nonnegative successor residues "
                "of largest cyclic gaps."
            )
            if x is not None:
                break
    except TimeLimit:
        result.update(status="none_found", witness=None,
                      note="The time limit was reached before another cut was fully checked.")
    except Exception as exc:
        result.update(status="error", witness=None,
                      note=f"Search failed with {type(exc).__name__}: {exc}.")
    print(json.dumps(result, allow_nan=False))


if __name__ == "__main__":
    main()
```
