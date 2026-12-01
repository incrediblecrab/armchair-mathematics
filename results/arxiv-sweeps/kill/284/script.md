```python
import time

START = time.monotonic()
SEARCH_END = START + 790
HARD_END = START + 885
deadline = SEARCH_END

import json
from fractions import Fraction
from itertools import combinations


# Strict reading: d is fixed before m tends to infinity. A win at any
# finite list of m's is not a refutation, so search the limiting inequality
# directly. Equal limiting constants are left unresolved.
#
# Put W_ii = 1, W_ij = 2 for an arc i->j, and W_ij = 0 otherwise.
# With n=dm and D(x)=diag(x), the expectation in the question is exactly
#
#   (m!)^d / (n 2^n) * [x_1^m ... x_d^m] trace((D(x) W)^n).
#
# The trace closes the word. There are (m!)^d assignments of distinct
# vertices to its positions and n choices of starting position. Since n>=3,
# the cycle never uses the same unordered vertex pair twice, so multiplying
# the within-block probabilities is valid.
#
# No nonregular Q is missed: W=J+S with J all ones and S skew-symmetric.
# For a nonnegative real Perron vector v, rho(W)=(sum v)^2/(v'v)<=d,
# with equality only for constant v, which requires regularity. The target
# coefficient is at most trace(W^n)<=d*rho(W)^n. For R_d it is asymptotic
# to a positive constant times d^n n^(-(d-1)/2), as explained below.
# There are only finitely many Q at each fixed d.
#
# For regular Q, P=W/d is doubly stochastic and primitive: balance forces
# equal arc counts in both directions across each cut, and there are loops.
# Fourier-invert the trace on the first d-1 letter counts (last phase zero).
# The only point with spectral radius one is the origin: equality in the
# Perron triangle inequality requires edge phases to be a common phase
# times vertex phase ratios, and the loops force all letter phases equal.
# Near zero the simple Perron branch has trace-projector amplitude one;
# its log gradient is the uniform mean, exactly the target counts divided
# by n. Gaussian rescaling of this isolated saddle gives the factor
# det(H)^(-1/2), H the log-Perron Hessian. All other leading factors are
# common at fixed d. Working on 1-perp merely changes the common Jacobian.
#
# On 1-perp write T=S/d. Summing stationary lag covariances gives
# d H = (I-T)^(-1) + (I-T')^(-1) - I = (I+T^2)(I-T^2)^(-1).
# This is positive definite since ||S||_2 <= d-1. Thus the SQUARED limiting
# constant, up to a common factor, is det(d^2 I+G)/det(d^2 I-G), G=S S'.
# The extra all-ones direction cancels. A strict win implies a win for all
# sufficiently large integer m for this one fixed Q.


class Expired(Exception):
    pass


def tick():
    if time.monotonic() >= deadline:
        raise Expired


pop = getattr(int, "bit_count", lambda x: bin(x).count("1"))


def positive_det(a):
    """Fraction-free symmetric elimination; only the lower triangle is stored."""
    prev = 1
    for k in range(len(a) - 1):
        tick()
        p = a[k][k]
        if p <= 0:
            raise ArithmeticError("nonpositive leading minor")
        for i in range(k + 1, len(a)):
            tick()
            row = a[i]
            b = row[k]
            for j in range(k + 1, i + 1):
                row[j] = (p * row[j] - b * a[j][k]) // prev
        prev = p
    if a[-1][-1] <= 0:
        raise ArithmeticError("nonpositive determinant")
    return a[-1][-1]


def score(rows):
    d = len(rows)
    plus, minus = [], []
    for i, ri in enumerate(rows):
        tick()
        # At distinct i,j exactly one endpoint contributes to the XOR,
        # whereas neither endpoint contributes to the skew-row dot product.
        g = [d - 2 * pop(ri ^ rows[j]) for j in range(i)]
        plus.append(g + [d * d + d - 1])
        minus.append([-v for v in g] + [d * d - d + 1])
    return Fraction(positive_det(plus), positive_det(minus))


def regular_stream(d):
    """Cover every regular isomorphism class; repeated labelings are harmless."""
    r = d // 2

    def visit(i, rows):
        tick()
        if i == d:
            yield tuple(rows)
            return
        need = r - pop(rows[i])
        if not 0 <= need <= d - i - 1:
            return

        # Tail vertices with identical arcs to the processed prefix can be
        # reordered freely at this stage. In each such consecutive cell
        # put the new row's out-neighbors first. Later splits preserve this
        # property, so every tournament admits at least one such labeling.
        ties = sum(1 << j for j in range(i + 2, d) if rows[j] == rows[j - 1])
        for wins in combinations(range(i + 1, d), need):
            tick()
            out = sum(1 << j for j in wins)
            if out & ~(out << 1) & ties:
                continue
            nxt = rows.copy()
            nxt[i] |= out
            for j in range(i + 1, d):
                if not (out >> j) & 1:
                    nxt[j] |= 1 << i
                have = pop(nxt[j])
                if not have <= r <= have + d - i - 2:
                    break
            else:
                yield from visit(i + 1, nxt)

    yield from visit(0, [0] * d)


def circulant(d, mask):
    # Step 1 is forward; bit s-2 reverses step s for 2<=s<=d//2.
    # Negation of all vertex labels lets us fix step 1 without loss.
    first = 0
    for s in range(1, d // 2 + 1):
        tick()
        step = d - s if s >= 2 and (mask >> (s - 2)) & 1 else s
        first |= 1 << step
    full = (1 << d) - 1
    return tuple(((first << i) & full) | (first >> (d - i)) for i in range(d))


def candidates(kind, d, reference):
    if kind == "regular_stream":
        yield from regular_stream(d)
    elif kind == "circulant_masks":
        for mask in range(1, 1 << (d // 2 - 1)):
            tick()
            yield circulant(d, mask)
    else:
        # A non-circulant search family: reverse a balanced directed triangle.
        a, b = d // 3, (2 * d) // 3
        q = list(reference)
        for i, j in ((0, a), (a, b), (b, 0)):
            if not (q[i] >> j) & 1:
                raise ArithmeticError("expected a directed triangle")
            q[i] ^= 1 << j
            q[j] ^= 1 << i
        yield tuple(q)


def rational_det(matrix):
    """Independent verifier's ordinary pivoted elimination over the rationals."""
    a = []
    for row in matrix:
        tick()
        a.append(list(map(Fraction, row)))
    result = Fraction(1)
    for k in range(len(a)):
        tick()
        pivot = next((i for i in range(k, len(a)) if a[i][k]), None)
        if pivot is None:
            return Fraction(0)
        if pivot != k:
            a[k], a[pivot] = a[pivot], a[k]
            result = -result
        p = a[k][k]
        result *= p
        for i in range(k + 1, len(a)):
            tick()
            if a[i][k]:
                scale = a[i][k] / p
                for j in range(k + 1, len(a)):
                    a[i][j] -= scale * a[k][j]
                a[i][k] = 0
    return result


def direct_volume(graph):
    """Rebuild the word transfer from explicit arcs and differentiate it directly."""
    d = len(graph)
    if d < 3 or d % 2 == 0 or any(len(row) != d for row in graph):
        raise ValueError("invalid witness dimensions")
    w = []
    for i, row in enumerate(graph):
        tick()
        if row[i] != "0" or any(c not in "01" for c in row):
            raise ValueError("invalid adjacency row")
        if any(row[j] == graph[j][i] for j in range(d) if i != j):
            raise ValueError("not a tournament")
        weights = [1 if i == j else 2 * int(row[j]) for j in range(d)]
        if sum(weights) != d:
            raise ValueError("regular limiting certificate does not apply")
        w.append(weights)

    # Directly from the defining word trace, tilt its row i by exp(t_i).
    # In a centered direction v the Perron root has derivative zero.
    # Normalize the right eigenvector's last entry to one. Differentiating
    # its equation at t=0 gives u'_last=0, u'_top=d B^(-1) v_top,
    # where B is the top principal minor of dI-W. Differentiating twice
    # and multiplying by the uniform left eigenvector gives
    #   d H(v,z) = v' u'_z + z' u'_v - v'z.
    # In the basis e_i-e_last this is the matrix
    #   K = d(B^(-1)+B^(-T)) - (I+J).
    # Compute det K by congruence with B, with no skew-spectrum formula.
    h = d - 1
    b = [[d * (i == j) - w[i][j] for j in range(h)] for i in range(h)]
    cols = list(zip(*b))
    sums = [sum(col) for col in cols]
    congruence = []
    for i in range(h):
        tick()
        row = []
        for j in range(h):
            tick()
            dot = sum(x * y for x, y in zip(cols[i], cols[j]))
            row.append(d * (b[i][j] + b[j][i]) - dot - sums[i] * sums[j])
        congruence.append(row)
    db = rational_det(b)
    dk = rational_det(congruence)
    if db <= 0 or dk <= 0:
        raise ArithmeticError("invalid direct word Hessian")
    return dk / (db * db)


def verify(rows, predicted):
    d = len(rows)
    graph, reference = [], []
    for i in range(d):
        tick()
        graph.append("".join(str((rows[i] >> j) & 1) for j in range(d)))
        reference.append("".join("1" if 0 < (j - i) % d <= d // 2 else "0"
                                 for j in range(d)))
    actual = direct_volume(reference) / direct_volume(graph)
    if actual <= 1 or actual != predicted:
        raise ArithmeticError("independent word-trace verification disagreed")
    return {"d": d, "adjacency_rows": graph,
            "squared_limiting_expectation_ratio": str(actual)}


def schedule():
    # Cheapest small exhaustive comparisons first. Rank subsequent finite
    # batches by estimated case count times cubic determinant work; the
    # estimates affect only scheduling, never the counts reported.
    for d in (3, 5, 7, 9):
        yield "regular_stream", d
    batches = []
    for d in range(11, 32, 2):
        batches.append(((1 << (d // 2 - 1)) * d**3, "circulant_masks", d))
    for d in (11, 13, 15, 17, 21, 31, 41, 61, 81, 101, 103):
        batches.append((2 * d**3, "triangle_reversal", d))
    for d, estimate in ((11, 250000), (13, 100000000)):
        batches.append((estimate * d**3, "regular_stream", d))
    for _, kind, d in sorted(batches):
        yield kind, d


def main():
    global deadline
    progress = []
    status, witness = "none_found", None
    note = "No strict limiting win was found; equal limiting constants remain unresolved."
    verifying = False
    try:
        for kind, d in schedule():
            tick()
            entry = [kind, d, 0, False]
            progress.append(entry)
            reference = circulant(d, 0)
            baseline = score(reference)
            for q in candidates(kind, d, reference):
                tick()
                value = baseline if q == reference else score(q)
                entry[2] += 1
                if value > baseline:
                    verifying = True
                    deadline = HARD_END
                    witness = verify(q, value / baseline)
                    status = "counterexample"
                    note = "The independently verified strict limiting advantage implies a win for all sufficiently large integer m."
                    break
            else:
                entry[3] = True
                continue
            break
    except Expired:
        if verifying:
            status = "error"
            note = "Independent verification did not finish before its deadline."
        else:
            note = "The timed search found no strict limiting win; equal limiting constants remain unresolved."
    except Exception as exc:
        status, witness = "error", None
        note = f"{type(exc).__name__}: {exc}."

    spans = [
        f"{kind}(d={d}): first {n}" + (" (complete)" if done else "")
        for kind, d, n, done in progress
    ]
    checked = (
        "Nonregular Q excluded analytically for every odd d>=3; regular "
        "strict-limit comparisons in the script's deterministic stream order "
        "(including repeated labelings; circulant masks start at 1): "
        + "; ".join(spans)
    )
    print(json.dumps({"status": status, "checked": checked,
                      "witness": witness, "note": note}, allow_nan=False))


if __name__ == "__main__":
    main()
```
