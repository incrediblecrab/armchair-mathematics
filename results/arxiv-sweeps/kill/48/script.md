```python
import time

DEADLINE = time.monotonic() + 870  # Leave time to unwind and serialize the result.

import json
import sys
from functools import reduce
from math import comb, gcd, prod

MAX_N = 512
P = 1_000_000_007  # Prime, larger than every degree tested.


class TimeUp(Exception):
    pass


def check_time():
    if time.monotonic() >= DEADLINE:
        raise TimeUp


def regular_prefixes(n, a, b, dmax):
    """For each d, certify nonsingularity modulo P or flag it for exact checking."""
    # Set t=x/y. The powers in f=F(t,1) and g=G(t,1) are disjoint
    # because a+b >= n+1. Let z_j be the coefficients of f-g on these nodes.
    nodes = list(range(n - b + 1)) + list(range(a, n + 1))
    # Write s=len(nodes)=c+d. Vanishing at +1 imposes sum j^r z_j=0
    # for r<c: falling factorials and powers span the same test space.
    # With w_j=1/prod_{i!=j}(j-i), interpolation gives sum w_j j^k=0
    # for k<s-1 (compare leading coefficients). Thus z_j=w_j h(j),
    # deg h<d, describes the entire d-dimensional kernel at +1.
    #
    # At -1 the tests acquire a factor (-1)^j, and the low block
    # acquires another minus sign because the polynomial is now f+g.
    # Substituting h gives a d-by-d matrix with entry moment[r+k].
    moments = [0] * (2 * dmax - 1)
    for j in nodes:
        check_time()
        den = prod(j - i for i in nodes if i != j)
        w = pow(den, -1, P)
        if j < a:
            w = -w
        if j % 2:
            w = -w
        for k in range(len(moments)):
            moments[k] += w
            w = w * j % P
    moments = [x % P for x in moments]

    # Eliminate using earlier rows only, preserving every row prefix.
    # Each leading square is invertible iff all its rows have distinct
    # pivots inside that square; a pivot outside leaves a zero truncated row.
    basis = []
    rightmost = -1
    for r in range(dmax):
        check_time()
        row = moments[r:r + dmax]
        for j, earlier in basis:
            u = row[j]
            if u:
                row = [(x - u * y) % P for x, y in zip(row, earlier)]
        j = next((i for i, x in enumerate(row) if x), dmax)
        if j < dmax:
            inv = pow(row[j], -1, P)
            basis.append((j, [x * inv % P for x in row]))
        rightmost = max(rightmost, j)
        yield rightmost <= r


def cases():
    # Acting on coordinates and on (F,G) by the same linear map:
    # swapping x,y swaps a,b; negating y swaps c,d; and (x+y,x-y)
    # gives (d,c,b,a). These symmetries also preserve the neighbor graph.
    # Sort each pair descending, then put the larger (sum, maximum) first.
    for N in range(20, MAX_N + 1, 2):
        H = N // 2
        for s in range(10, H + 1):  # s=c+d; smaller systems first
            t = N - s
            dmax = (s - 4) // 2
            for b in range(max(3, t - (H - 3)), (t - 4) // 2 + 1):
                a = t - b
                dmin = b if t == s else 3
                for d, regular in enumerate(regular_prefixes(H - 1, a, b, dmax), 1):
                    if d >= dmin:
                        yield (N, s, b, d), (a, b, s - d, d), regular


def direct_solution(m, n):
    """Intersect the original Taylor-equation kernels over Q using integer bases."""
    if n < 0:
        return None
    a, b, c, d = m
    cols = [(0, j) for j in range(a, n + 1)]
    cols += [(1, j) for j in range(n - b + 1)]
    width = len(cols)
    if not width:
        return None
    basis = [[int(i == j) for j in range(width)] for i in range(width)]

    for root, order, gsign in ((1, c, -1), (-1, d, 1)):
        for r in range(order):
            check_time()
            row = [
                (gsign if side else 1) * comb(j, r) * root ** (j - r)
                if j >= r else 0
                for side, j in cols
            ]
            values = [sum(x * y for x, y in zip(row, v)) for v in basis]
            p = next((i for i, x in enumerate(values) if x), None)
            if p is None:
                continue
            # One independent equation: cancel its value on every other
            # basis vector using vector p, then discard vector p.
            new_basis = []
            for i, (v, value) in enumerate(zip(basis, values)):
                if i == p:
                    continue
                if value:
                    check_time()
                    v = [values[p] * x - value * y for x, y in zip(v, basis[p])]
                    g = reduce(gcd, v, 0)
                    v = [x // g for x in v]
                new_basis.append(v)
            basis = new_basis
            if not basis:
                return None

    pair = [[0] * (n + 1) for _ in range(2)]
    for (side, j), x in zip(cols, basis[0]):
        pair[side][j] = x
    return pair


def satisfies(m, n, F, G):
    """Check the explicit pair by synthetic division rather than kernel equations."""
    a, b, c, d = m
    if not (any(F) or any(G)) or any(F[:a]) or any(G[max(0, n - b + 1):]):
        return False
    for root, order, sign in ((1, c, -1), (-1, d, 1)):
        poly = [x + sign * y for x, y in zip(F, G)]
        for _ in range(order):
            check_time()
            for j in range(len(poly) - 2, -1, -1):
                poly[j] += root * poly[j + 1]
            if poly and poly[0]:
                return False
            poly = poly[1:]
    return True


def verify_peak(m):
    n = sum(m) // 2 - 1
    pair = direct_solution(m, n)
    if pair is None:  # A modular rank drop need not persist over Q.
        return None

    e = n
    while e > 0:
        lower = direct_solution(m, e - 1)
        if lower is None:
            break
        e, pair = e - 1, lower
    if not satisfies(m, e, *pair):
        raise ArithmeticError("reconstructed pair failed direct divisibility")

    # Existence persists in every higher degree by multiplication by y.
    # A decreased neighbor admits the center pair in degree e; an increased
    # neighbor admits it in degree e+1 after multiplication by the changed line.
    # The following exclusions therefore establish their exact least degrees.
    for i in range(4):
        for step, degree in ((-1, e - 1), (1, e)):
            v = list(m)
            v[i] += step
            if direct_solution(v, degree) is not None:
                return None

    F, G = (poly + [0] * (n - e) for poly in pair)  # Lift by y**(n-e).
    return {
        "m": m, "e": e, "degree": n,
        "coefficient_order": "index j multiplies x^j*y^(degree-j)",
        "F": F, "G": G,
    }


def main():
    last = checked = witness = None
    status = "none_found"
    note = "No peak was found, and the paper gives no numerical cutoff for comparison."
    try:
        for key, m, regular in cases():
            # Full rank mod P implies full rank over Q. Then e=N/2:
            # in degree N/2 there are N+2 unknowns and at most N equations.
            # The same count gives gap >=1 at odd totals, ruling out a peak.
            witness = None if regular else verify_peak(m)
            last = key
            if witness is not None:
                status = "counterexample"
                gap = sum(m) - 2 * witness["e"]
                note = f"Direct computation gives gap {gap} at m and {gap - 1} at each neighbor."
                break
        else:
            checked = f"All ordered quadruples satisfying the hypotheses with even N <= {MAX_N}."
    except TimeUp:
        note = "No peak was found before the time limit, and the paper specifies no numerical cutoff."
    except Exception as exc:
        status, witness = "error", None
        note = f"The search stopped with {type(exc).__name__}: {exc}."

    if checked is None:
        checked = (
            "No admissible quadruples completed." if last is None else
            f"All ordered quadruples satisfying the hypotheses whose canonical representative "
            f"(a,b,c,d) has (N,c+d,b,d) lexicographically <= {last}; sort each pair "
            "descending and sort the two pairs descending by (sum, maximum)."
        )
    return {"status": status, "checked": checked, "witness": witness, "note": note}


if __name__ == "__main__":
    if hasattr(sys, "set_int_max_str_digits"):
        sys.set_int_max_str_digits(0)  # Permit serialization of large computed coefficients.
    print(json.dumps(main(), separators=(",", ":")))
```
