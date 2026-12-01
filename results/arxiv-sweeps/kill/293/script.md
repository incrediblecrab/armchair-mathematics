```python
import time

START = time.monotonic()
DEADLINE = START + 875  # Leave time for verification and printing.

import json
from fractions import Fraction as F


class OutOfTime(Exception):
    pass


def tick():
    if time.monotonic() >= DEADLINE:
        raise OutOfTime


pop = getattr(int, "bit_count", lambda x: bin(x).count("1"))
GRID = tuple((1 + i // 19, 1 + i % 19) for i in range(361))
FAIR = GRID.index((10, 10))
K_CAP = 63
HIST_CAP = 8192


# Strict reading: ties are not MSTD, and only a strict inequality between
# LIMIT probabilities refutes the claim. The grid lies in the open domain.
#
# Why independent stationary fringes test the specified limit:
# For fixed H, the two end blocks become independent as n -> infinity
# (the positive two-state transition matrix mixes). The right block read
# backwards has the same transition law, by stationary detailed balance.
# If no middle sum or difference is missing, the sign of the cardinality
# difference is exactly the sign of the fringe score: the two full ranges
# both have 2n+1 elements, and the two extreme regions each have 2(H+1).
#
# Middle omissions have probability tending to zero uniformly as H grows
# (apart from difference zero, absent only for the empty set). Indeed the
# chain dominates iid Bernoulli(m), m=min(1-p,q), by using a fresh uniform
# variable per transition; the stationary initial probability is also >=m.
# A sum at distance s from the nearer endpoint has floor((s+1)/2)
# disjoint off-diagonal pairs. For difference d>0, the n-d+1 edges (i,i+d)
# form disjoint paths with a matching of at least (n-d+1)/2 edges.
# Thus geometric union bounds suffice, and rho = lim_{H->infty} f_H.
#
# On the SAME infinite pair of fringes, extending K to H can turn a loss
# into a win only by missing some cross sum s>K. It can turn a win into a
# loss only by missing some self sum s>K. We use these one-sided bounds
# rather than charging all three tails in both directions. In the fair
# model the cross-miss probability at s is (3/4)^(s+1): its s+1 pairs
# involve disjoint independent bits.


def self_tail(a, b, k):
    """Union bound for both self-sum tails; also return a checkable potential."""
    p, q = F(a, 20), F(b, 20)
    pi0 = (1 - q) / (2 - p - q)

    # Read a stationary word outwards from the center of the candidate sum.
    # Until a 11 pair appears, the pair state is 00 or mixed. Each outward
    # step uses two independent transitions, one reversed (hence identical).
    u, v = p * p, 2 * p * (1 - p)
    w, z = p * (1 - q), p * q + (1 - p) * (1 - q)
    det = (1 - u) * (1 - z) - v * w
    g0, gm = (1 - z + v) / det, (1 - u + w) / det
    # g=(I-Q)^(-1)1 sums survival over all subsequent radii.
    x, y = g0, gm
    for _ in range((k + 1) // 2):
        tick()
        x, y = u * x + v * y, w * x + z * y

    # For even sum 2j, the center must be zero, followed by j steps.
    # For odd sum 2j+1, start with a non-11 adjacent pair, then take j steps.
    # Since k is odd, both tails start at the same j=(k+1)/2.
    return 2 * (pi0 * (1 + p) * x + 2 * pi0 * (1 - p) * y), (g0, gm)


def fringe_layer(k, powers):
    """Exact numerators of stationary f_k for the whole grid, in one traversal."""
    length = k + 1
    mask = (1 << length) - 1
    high = [mask ^ ((1 << j) - 1) for j in range(length)] + [0] * (length + 1)
    hist = {}
    nums = [0] * len(GRID)

    def flush():
        for (c00, c11, e01, e10), coefficient in hist.items():
            tick()
            for i, (a, b) in enumerate(GRID):
                tick()
                nums[i] += (coefficient * powers[a][c00] * powers[b][c11]
                            * powers[20 - a][e01] * powers[20 - b][e10])
        hist.clear()

    def win(d, left, right, copies):
        prev = (1 << (d - 1)) - 1
        ln, rn = left >> 1, right >> 1
        c11 = pop(left & ln) + pop(right & rn)
        changes = pop((left ^ ln) & prev) + pop((right ^ rn) & prev)
        c00 = 2 * (d - 1) - changes - c11
        # The two initial stationary numerators are 20-a for a one and
        # 20-b for a zero; their common denominator is 40-a-b.
        e01 = pop(ln) + pop(rn) - c11 + (left & 1) + (right & 1)
        e10 = 2 * d - c00 - c11 - e01
        key = c00, c11, e01, e10
        # Unseen continuations have total conditional probability one.
        hist[key] = hist.get(key, 0) + copies * powers[20][2 * (length - d)]
        if len(hist) >= HIST_CAP:
            flush()

    def visit(d, left, right, ll, rr, lr, copies):
        tick()
        il = (left & -left).bit_length() - 1 if left else d
        ir = (right & -right).bit_length() - 1 if right else d
        # Filling every unknown bit adds a suffix to each attainable set.
        # E.g. its first possible new left self sum is d+min(left), or 2d
        # if the left prefix is empty. The bitmaps are clipped at k.
        if pop(ll | high[d + il]) + pop(rr | high[d + ir]) <= 2 * pop(lr):
            return
        if pop(ll) + pop(rr) > 2 * pop(lr | high[d + min(il, ir)]):
            win(d, left, right, copies)
            return

        bit = 1 << d
        dl, dr = (left << d) & mask, (right << d) & mask
        diag = (bit << d) & mask
        nl, nr = ll | dl | diag, rr | dr | diag
        visit(d + 1, left, right, ll, rr, lr, copies)
        if left == right:
            # At the first unequal bit, the swapped subtree has equal weight.
            visit(d + 1, left | bit, right, nl, rr, lr | dr, 2 * copies)
        else:
            visit(d + 1, left | bit, right, nl, rr, lr | dr, copies)
            visit(d + 1, left, right | bit, ll, nr, lr | dl, copies)
        visit(d + 1, left | bit, right | bit, nl, nr, lr | dl | dr | diag, copies)

    visit(0, 0, 0, 0, 0, 0, 1)
    flush()
    return nums  # denominator at (a,b): (40-a-b)^2 * 20^(2k)


def direct_fringe(a, b, k):
    """Independent check using the actual A+A and A-A definitions."""
    n = 2 * k + 1
    # For any n >= 2k+1 the extreme membership tests use just the two
    # collars and give identical results on corresponding collar words.
    # Use their limiting joint weights, NOT the adjacent-block law at this n.
    start = (20 - b, 20 - a)
    trans = ((a, 20 - a), (20 - b, b))
    back = [[0, 0], [0, 0]]
    for i in (0, 1):
        for j in (0, 1):
            back[i][j], rem = divmod(start[j] * trans[j][i], start[i])
            if rem:
                raise ArithmeticError("reverse transition did not scale exactly")

    # Encode P_A(x)=sum_{i in A} x^i in carry-free base 2^width.
    # P_A^2 counts actual sums. P_A * P_{n-A} counts actual differences
    # shifted by n. Both extreme regions now use the SAME coefficient mask.
    width = (n + 1).bit_length() + 1
    half = 1 << (width - 1)
    at = [1 << (width * j) for j in range(2 * n + 1)]
    band = sum(at[j] + at[2 * n - j] for j in range(k + 1))
    fill, flags = (half - 1) * band, half * band

    def occupied(product):
        # Every coefficient is < half, so adding half-1 detects nonzeros
        # at the selected positions without carrying between coefficients.
        return pop((product + fill) & flags)

    unknown = [0] * (k + 2)
    for d in range(k, -1, -1):
        tick()
        unknown[d] = unknown[d + 1] + at[d] + at[n - d]
    scale = [20 ** (2 * j) for j in range(k + 2)]
    den = sum(start) ** 2 * scale[k]

    def count(d, aset, reflected, last_l, last_r, mass):
        tick()
        biggest, mirror = aset + unknown[d], reflected + unknown[d]
        if occupied(biggest * biggest) <= occupied(aset * reflected):
            return 0
        if occupied(aset * aset) > occupied(biggest * mirror):
            return mass * scale[k + 1 - d] if d else den
        wl = trans[last_l] if d else start
        wr = back[last_r] if d else start
        total = 0
        for x in (0, 1):
            for y in (0, 1):
                total += count(d + 1, aset + x * at[d] + y * at[n - d],
                               reflected + y * at[d] + x * at[n - d],
                               x, y, mass * wl[x] * wr[y])
        return total

    return F(count(0, 0, 0, 0, 0, 1), den)


def verify(a, b, lower_record, upper_record):
    lower, k, expected, potential = lower_record
    upper, ku, expected_u = upper_record
    f = direct_fringe(a, b, k)
    fu = direct_fringe(10, 10, ku)
    if f != expected or fu != expected_u:
        raise ArithmeticError("direct sum/difference counts disagree")

    # Check the tail certificate against individual transitions, without
    # relying on the two-state reduction or matrix inverse used in search.
    p, q = F(a, 20), F(b, 20)
    tr = ((p, 1 - p), (1 - q, q))
    pi = ((1 - q) / (2 - p - q), (1 - p) / (2 - p - q))
    states = ((0, 0), (0, 1), (1, 0))
    mat = [[tr[i][u] * tr[j][v] for u, v in states] for i, j in states]
    g = (potential[0], potential[1], potential[1])
    for h in range(3):
        if g[h] < 0 or g[h] != 1 + sum(mat[h][j] * g[j] for j in range(3)):
            raise ArithmeticError("invalid survival potential")
    # g >= 0 and g=1+Qg bound every partial occupation sum by telescoping.
    mass = [pi[i] * tr[i][j] + (pi[0] if i == j == 0 else 0)
            for i, j in states]
    for _ in range((k + 1) // 2):
        tick()
        mass = [sum(mass[h] * mat[h][j] for h in range(3)) for j in range(3)]
    verified_l = f - 2 * sum(mass[j] * g[j] for j in range(3))
    # At s=ku+1 the fair cross miss has 3^(ku+2) allowed assignments
    # out of 4^(ku+2); each successive tail term is 3/4 of its predecessor.
    verified_u = min(F(1), fu + F(4 * 3 ** (ku + 2), 4 ** (ku + 2)))
    if verified_l != lower or verified_u != upper or not verified_l > verified_u:
        raise ArithmeticError("strict limiting inequality was not verified")
    return {
        "p": str(p), "q": str(q), "K": k, "f_K": str(f),
        "rho_lower": str(verified_l),
        "uniform": {"K": ku, "f_K": str(fu), "rho_upper": str(verified_u)},
    }


def main():
    global DEADLINE
    full, partial, k = 0, 0, 3
    status, witness = "none_found", None
    note = "No strict refutation was certified in the completed comparisons."
    verifying = False
    try:
        # Fixed caps on exponent tables, recursion depth and histogram size;
        # neither enumerator stores a word catalogue or Cartesian power.
        powers = []
        for x in range(21):
            tick()
            powers.append([x ** e for e in range(2 * (K_CAP + 1) + 1)])
        best_l = [None] * len(GRID)
        best_u = None

        # Increasing widths, all pairs per width. These are limit comparisons,
        # not repetitions of the reported finite-n Monte Carlo experiment.
        for k in range(3, K_CAP + 1, 2):
            tick()
            nums = fringe_layer(k, powers)
            scale = powers[20][2 * k]
            fu = F(nums[FAIR], 20 ** 2 * scale)
            upper = min(F(1), fu + 4 * F(3, 4) ** (k + 2))
            if best_u is None or upper < best_u[0]:
                best_u = upper, k, fu

            for i, (a, b) in enumerate(GRID):
                tick()
                f = F(nums[i], (40 - a - b) ** 2 * scale)
                err, potential = self_tail(a, b, k)
                lower = f - err
                if best_l[i] is None or lower > best_l[i][0]:
                    best_l[i] = lower, k, f, potential
                partial = i + 1
                if best_l[i][0] > best_u[0]:
                    verifying = True
                    DEADLINE = START + 890
                    witness = verify(a, b, best_l[i], best_u)
                    status = "counterexample"
                    note = "Independent definition-based counts and tail bounds certify the strict limiting inequality."
                    break
            if witness is not None:
                break
            full, partial = k, 0
    except OutOfTime:
        if verifying:
            status = "error"
            note = "The time budget expired during independent verification, so no witness is reported."
    except Exception as exc:
        status, witness = "error", None
        note = f"{type(exc).__name__}: {exc}."

    checked = (
        "Grid (p,q)=(a/20,b/20), index i=19*(a-1)+(b-1), 1<=a,b<=19; "
        "exact stationary f_K and strongest accumulated lower versus fair upper bounds; "
        + (f"all 361 indices at odd K=3..{full}" if full else "no complete grid layer")
        + (f"; additionally i=0..{partial-1} at K={k}" if partial else "")
        + "; unfinished comparisons excluded."
    )
    print(json.dumps({"status": status, "checked": checked, "witness": witness,
                      "note": note}, separators=(",", ":")))


if __name__ == "__main__":
    main()
```
