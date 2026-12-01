```python
import json
import time
from collections import deque
from fractions import Fraction
from math import isqrt

DEADLINE = time.monotonic() + 870
LIMIT = 30
NAMED = (7, 5, 6)


class TimeLimit(Exception):
    pass


def poll():
    if time.monotonic() >= DEADLINE:
        raise TimeLimit


def quotient_polynomial(a, b, c):
    # det(xI-Q) = (x-A)(x(x-C)-4bc) - 4acx.
    A, C = 2 * (a - 1), 2 * (c - 1)
    return (1, -A - C, A * C - 4 * c * (a + b), 4 * A * b * c)


def cubic_splits(poly, bound):
    _, h2, h1, h0 = poly
    for r in range(-bound, bound + 1):
        poll()
        s = h2 + r
        t = h1 + r * s
        if h0 + r * t == 0:
            # The remaining factor is x^2 + sx + t, including multiplicities.
            disc = s * s - 4 * t
            if disc < 0:
                return False
            k = isqrt(disc)
            return k * k == disc and (k - s) % 2 == 0
    return False


def epsilon_from_word(a, b, c, d):
    if min(a, b, c, d) < 1:
        raise ValueError("run lengths must be positive")
    word = [0] * a + [1] * b + [0] * c + [1] * d
    adj = [[] for _ in word]
    for v, bit in enumerate(word):
        poll()
        if bit:
            for u in range(v):
                adj[v].append(u)
                adj[u].append(v)

    distances, ecc = [], []
    for source in range(len(word)):
        poll()
        dist = [-1] * len(word)
        dist[source] = 0
        queue = deque([source])
        while queue:
            poll()
            u = queue.popleft()
            for v in adj[u]:
                if dist[v] == -1:
                    dist[v] = dist[u] + 1
                    queue.append(v)
        if -1 in dist:
            raise ArithmeticError("the word graph is unexpectedly disconnected")
        distances.append(dist)
        ecc.append(max(dist))

    matrix = []
    for u, row in enumerate(distances):
        poll()
        matrix.append([x if x == max(ecc[u], ecc[v]) else 0
                       for v, x in enumerate(row)])
    return matrix


def shifted_nullity(matrix, k):
    n = len(matrix)
    rows = [list(map(Fraction, row)) for row in matrix]
    for i in range(n):
        rows[i][i] -= k
    rank = 0
    for col in range(n):
        poll()
        p = next((i for i in range(rank, n) if rows[i][col]), None)
        if p is None:
            continue
        rows[p], rows[rank] = rows[rank], rows[p]
        pivot = rows[rank]
        for i in range(rank + 1, n):
            poll()
            row = rows[i]
            if row[col]:
                ratio = row[col] / pivot[col]
                row[col] = 0
                for j in range(col + 1, n):
                    row[j] -= ratio * pivot[j]
        rank += 1
    return n - rank


def verify(a, b, c, d):
    # Independent of the quotient and its polynomial. The full epsilon matrix
    # is symmetric, so eigenspace dimensions count algebraic multiplicities.
    matrix = epsilon_from_word(a, b, c, d)
    bound = max(map(sum, matrix))  # Nonnegative entries: absolute row-sum bound.
    spectrum = []
    remaining = len(matrix)
    for k in range(-bound, bound + 1):
        poll()
        multiplicity = shifted_nullity(matrix, k)
        if multiplicity:
            spectrum.append([k, multiplicity])
            remaining -= multiplicity
    if remaining < 0:
        raise ArithmeticError("integer eigenspace dimensions exceed the matrix size")
    return {"a": a, "b": b, "c": c, "d": d,
            "integer_eigenvalue_multiplicities": spectrum,
            "noninteger_eigenvalue_count": remaining}


def search():
    # Strict equality reading: one fixed F(a,b,c)=0 of total degree three,
    # with integer coefficients and no auxiliary unknowns. On a=c=1, four
    # distinct required zeros force F(1,b,1) to vanish identically; one
    # required nonzero on that line then contradicts the characterization.
    # This argument does not address criteria with auxiliary unknowns.
    #
    # d=1 is in the domain of every claimed all-d assertion. Moreover, for
    # any d>=1 the last run has eccentricity 1 and all earlier vertices have
    # eccentricity 2. Thus the last run contributes only a separate J_d-I_d
    # block, with integer spectrum, and does not change the earlier block.
    positives, negative, named = [], None, None
    direct = []  # At most six graph checks; no catalogue of the scan.
    done, last, error, timed_out = 0, None, None, False

    try:
        for total in range(3, 3 * LIMIT + 1):
            poll()
            for a in range(max(1, total - 2 * LIMIT), min(LIMIT, total - 2) + 1):
                poll()
                for b in range(max(1, total - a - LIMIT), min(LIMIT, total - a - 1) + 1):
                    poll()
                    c = total - a - b
                    poly = quotient_polynomial(a, b, c)
                    # The third row attains the largest absolute row sum of Q.
                    integral = cubic_splits(poly, 2 * (total - 1))
                    done += 1
                    last = (a, b, c)

                    on_line = a == c == 1
                    need_line = on_line and (
                        (integral and len(positives) < 4)
                        or (not integral and negative is None)
                    )
                    if last != NAMED and not need_line:
                        continue

                    case = verify(a, b, c, 1)
                    direct.append((a, b, c, 1))
                    if (case["noninteger_eigenvalue_count"] == 0) != integral:
                        raise ArithmeticError(f"quotient and graph disagree at {last}")
                    if last == NAMED and not integral:
                        case["quotient_charpoly_descending"] = poly
                        named = case
                    if need_line:
                        if integral:
                            positives.append(case)
                        else:
                            negative = case
    except TimeLimit:
        timed_out = True
    except (ArithmeticError, ValueError, MemoryError) as exc:
        error = f"{type(exc).__name__}: {exc}"

    checked = (f"d=1; first {done} of {LIMIT**3} triples in 1<=a,b,c<={LIMIT}, "
               f"ordered by (a+b+c,a,b,c), last={last}; full graph spectra "
               f"tested directly at (a,b,c,d)={direct}")
    if timed_out:
        checked += "; stopped at the wall-time guard"
    if error is not None:
        return {"status": "error", "checked": checked, "witness": None,
                "note": f"Exact computation stopped with {error}."}

    witness, claims = {}, []
    if named is not None:
        witness["named_all_d_example"] = named
        claims.append("the named all-d example")
    if len(positives) == 4 and negative is not None:
        witness["cubic_equality_obstruction"] = {
            "four_required_zeros_on_a_eq_c_eq_1": positives,
            "required_nonzero_on_same_line": negative,
        }
        claims.append("a cubic equality in (a,b,c) alone")
    if witness:
        return {"status": "counterexample", "checked": checked, "witness": witness,
                "note": "The verified cases refute " + " and ".join(claims)
                        + ", not infinitude or criteria with auxiliary unknowns."}
    return {"status": "none_found", "checked": checked, "witness": None,
            "note": "No refutation was independently certified in the completed range."}


if __name__ == "__main__":
    print(json.dumps(search(), separators=(",", ":"), allow_nan=False))
```
