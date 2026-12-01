```python
import time

# Leave time for unwinding and printing. Wall time is never used in algebra.
DEADLINE = time.monotonic() + 870

import json
from functools import lru_cache, reduce
from itertools import combinations, product
from math import comb, gcd, prod


class Deadline(Exception):
    pass


def poll():
    if time.monotonic() >= DEADLINE:
        raise Deadline


# Strict reading: essential, central, tame multiarrangements; generic means
# the field K = Q(lambda_1,...,lambda_k) of INDEPENDENT weights, not a
# particular complex twist. Extending constants from Q to C preserves ranks.
# Any two distinct lines below are essential in C^2. Tameness holds: Omega^0
# is S, Omega^2 is free, and Q*Omega^1 is a submodule of S^2, hence has
# projective dimension <= 1 by Hilbert syzygy applied to its cokernel.
LINES = ((1, 0), (2, 1), (1, 1), (0, 1), (-1, 1), (-2, 1))
PRIME = 65537


def rank(rows, width, mod=0):
    """Streaming echelon rank over F_mod, or over Q using primitive Z rows."""
    pivots = [None] * width
    count = 0
    for raw in rows:
        poll()
        row = [x % mod for x in raw] if mod else list(raw)
        for j in range(width):
            poll()
            c = row[j]
            if not c:
                continue
            pivot = pivots[j]
            if pivot is None:
                tail = row[j:]
                if mod:
                    inv = pow(c, mod - 2, mod)
                    tail = [x * inv % mod for x in tail]
                else:
                    g = reduce(gcd, tail, 0)
                    tail = [x // g for x in tail]
                pivots[j] = tail
                count += 1
                break
            if mod:
                row[j:] = [(x - c * y) % mod
                           for x, y in zip(row[j:], pivot)]
            else:
                g = gcd(c, pivot[0])
                a, b = pivot[0] // g, c // g
                tail = [a * x - b * y for x, y in zip(row[j:], pivot)]
                g = reduce(gcd, tail, 0)
                row[j:] = [x // g for x in tail] if g > 1 else tail
        if count == width:
            break
    return count


def simplex(k, degree):
    """Stream nonnegative integer k-tuples of sum <= degree."""
    if not k:
        yield ()
        return
    for a in range(degree + 1):
        poll()
        for rest in simplex(k - 1, degree - a):
            poll()
            yield (a,) + rest


def generic_rank(make_rows, width, k, degree, upper, modular_screen):
    # An evaluated nonzero minor, even modulo a prime, gives a LOWER bound
    # over K. Only saturation of a proved upper bound can end the test early.
    w = tuple(37 + i for i in range(k))
    best = rank(make_rows(w), width, PRIME if modular_screen else 0)
    if best > upper:
        raise ArithmeticError("rank exceeds the complex's upper bound")
    if best == upper:
        return best

    # Only 'degree' rows depend on weights, and those rows are affine.
    # Every minor thus has total degree <= degree. The simplex is unisolvent:
    # products of binom(lambda_i, a_i), |a| <= degree, give a unit triangular
    # evaluation matrix there. No symbolic determinant or grid is stored.
    for w in simplex(k, degree):
        poll()
        best = max(best, rank(make_rows(w), width))
        if best > upper:
            raise ArithmeticError("exact rank exceeds its upper bound")
        if best == upper:
            break
    return best


@lru_cache(maxsize=512)
def jet_row(d, h, s):
    # Coefficient order in the search is x^(d-j)y^j, first A then B.
    u, v = h
    if v == 0:  # h=x: the x^s coefficient of B must vanish.
        row = [0] * (2 * (d + 1))
        row[d + 1 + d - s] = 1
        return tuple(row)
    a = -u  # h=y-a*x
    jet = [comb(j, s) * a ** (j - s) if j >= s else 0
           for j in range(d + 1)]
    return tuple(-v * z for z in jet) + tuple(u * z for z in jet)


@lru_cache(maxsize=1024)
def sample_data(d, hs, t):
    # Clear all denominators at (1,t), without specializing any weight.
    values = [u + v * t for u, v in hs]
    den = prod(values)
    cof = [den // value for value in values]
    twist = tuple((-v * c, u * c) for (u, v), c in zip(hs, cof))
    powers = tuple(t ** j for j in range(d + 1))
    da = tuple(-den * j * powers[j - 1] if j else 0 for j in range(d + 1))
    db = tuple(den * (d - j) * z for j, z in enumerate(powers))
    return twist, powers, da, db


def search_dimension(d, hs, ms):
    # For alpha=(A dx+B dy)/Q, impose h_i^m_i | u_i B-v_i A.
    # On this subspace Q*nabla(alpha) has polynomial coefficient
    # B_x-A_y + sum_i (lambda_i-m_i)*(u_i B-v_i A)/h_i.
    # It is homogeneous of degree d-1, hence d distinct evaluations off
    # the lines suffice (for d=0 it is already zero).
    def rows(w):
        for h, m in zip(hs, ms):
            poll()
            for s in range(min(m, d + 1)):
                yield jet_row(d, h, s)
        shifts = tuple(z - m for z, m in zip(w, ms))
        for t in range(3, 3 + d):
            poll()
            twist, powers, da, db = sample_data(d, hs, t)
            a = sum(z * pair[0] for z, pair in zip(shifts, twist))
            b = sum(z * pair[1] for z, pair in zip(shifts, twist))
            yield ([x + a * p for x, p in zip(da, powers)] +
                   [x + b * p for x, p in zip(db, powers)])

    # Omega^0=S since every h_i^m_i must divide its numerator. Contracting
    # nabla(f) with Euler gives (deg(f)+sum lambda_i)*f, so H^0=0 in every
    # degree over K. The incoming image here has exactly the dimension of
    # S_(d+1-deg Q). Other degrees cannot contribute: nabla is homogeneous.
    image = max(0, d + 2 - sum(ms))
    width = 2 * (d + 1)
    r = generic_rank(rows, width, len(hs), d, width - image, True)
    return width - r - image


def verify(d, hs, ms):
    # Independent coefficient-level calculation, without jets, evaluation
    # in x,y, or modular arithmetic. Introduce actual quotient polynomials
    # C_i via u_i B-v_i A=h_i^m_i C_i. They are unique, so introducing them
    # does not change the kernel dimension. Here coefficients index x^j,
    # the reverse of the search ordering.
    n = d + 1
    sizes = [max(0, n - m) for m in ms]
    width = 2 * n + sum(sizes)
    constraints = []
    terms = []
    offset = 2 * n
    for (u, v), m, size in zip(hs, ms, sizes):
        poll()
        power = [comb(m, j) * u ** j * v ** (m - j) for j in range(m + 1)]
        lower = [comb(m - 1, j) * u ** j * v ** (m - 1 - j)
                 for j in range(m)]
        block = [[0] * width for _ in range(n)]
        for j in range(n):
            block[j][j] = -v
            block[j][n + j] = u
        for j in range(size):
            poll()
            for s, value in enumerate(power):
                block[j + s][offset + j] -= value
        constraints.extend(block)
        terms.append((offset, size, lower))
        offset += size

    def rows(w):
        yield from constraints
        # Coefficients of Q*nabla(alpha) directly after substituting C_i:
        # B_x-A_y + sum_i (lambda_i-m_i) h_i^(m_i-1) C_i.
        closed = [[0] * width for _ in range(d)]
        for j, row in enumerate(closed):
            row[j] = -(d - j)
            row[n + j + 1] = j + 1
        for weight, m, (off, size, lower) in zip(w, ms, terms):
            poll()
            for j in range(size):
                for s, value in enumerate(lower):
                    closed[j + s][off + j] += (weight - m) * value
        yield from closed

    source = max(0, d + 1 - sum(ms) + 1)
    r = generic_rank(rows, width, len(hs), d, width - source, False)
    # Strictly more closed forms than the whole polynomial source is a
    # direct certificate of nonexactness, even just using an image bound.
    return width - r, source


def cases():
    # Cheapest first by matrix width, then row-count bound. Include the
    # suggested range, extend through degree 16, and include all six lines.
    for d in range(17):
        poll()
        for total in range(2, 19):
            poll()
            for k in range(2, 7):
                if not k <= total <= 3 * k:
                    continue
                for indices in combinations(range(6), k):
                    poll()
                    for ms in product((1, 2, 3), repeat=k):
                        poll()
                        if sum(ms) == total:
                            yield d, total, k, indices, ms


def main():
    done = 0
    last = None
    witness = None
    verifying = False
    status = "none_found"
    note = "No generic failure was found in the completed range."
    try:
        for case in cases():
            poll()
            d, total, k, indices, ms = case
            hs = tuple(LINES[i] for i in indices)
            dim = search_dimension(d, hs, ms)
            if dim:
                verifying = True
                kernel, image = verify(d, hs, ms)
                if kernel <= image or kernel - image != dim:
                    raise ArithmeticError("independent cohomology calculations disagree")
                witness = {
                    "ambient": "C^2 with coordinates x,y",
                    "lines": [{"h_coefficients_xy": h, "multiplicity": m,
                               "weight": "lambda_" + str(i + 1)}
                              for i, (h, m) in enumerate(zip(hs, ms))],
                    "weights": "algebraically independent indeterminates",
                    "cohomological_degree": 1,
                    "homogeneous_numerator_degree": d,
                    "kernel_dimension": kernel,
                    "image_dimension": image,
                    "cohomology_dimension": dim,
                }
                status = "counterexample"
                note = "Independent coefficient equations confirm generic nonzero first cohomology."
            done += 1
            last = case
            if witness is not None:
                break
    except Deadline:
        if verifying:
            status = "error"
            note = "The time cutoff interrupted independent verification of a candidate."
        else:
            note = "The time cutoff was reached without a verified counterexample."
    except Exception as exc:
        status = "error"
        witness = None
        note = f"Computation stopped with {type(exc).__name__}: {exc}."

    checked = (
        "H^0 in all degrees by the Euler identity for the plane family; "
        f"H^1 for the first {done} tuples (d,M,k,I,m) in lexicographic order, "
        "0<=d<=16 numerator degree, 2<=k<=6 lines, I increasing zero-based "
        "indices into (x,y+2x,y+x,y,y-x,y-2x), m in {1,2,3}^k in I order, "
        f"M=sum(m); last completed tuple: {last}"
    )
    print(json.dumps({"status": status, "checked": checked,
                      "witness": witness, "note": note}, separators=(",", ":")))


if __name__ == "__main__":
    main()
```
