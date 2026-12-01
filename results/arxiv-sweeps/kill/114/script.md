```python
import json
from fractions import Fraction
from itertools import combinations, product
from time import monotonic

DEADLINE = monotonic() + 870
BLOCKS = ("[0,1/2)", "[1/2,1]")
MATRIX = (("9/10", "0"), ("0", "9/10"))


def tick():
    if monotonic() >= DEADLINE:
        raise TimeoutError


def cut_score(n, edges):
    m = len(edges)
    red_if_uncut = 9**m
    numerator = 0
    # Swapping the two equal blocks preserves both products, so fix vertex n-1.
    for mask in range(1 << (n - 1)):
        tick()
        cut = 0
        for u, v in edges:
            tick()
            cut += ((mask >> u) ^ (mask >> v)) & 1
        # With denominator 10**m, blue contributes a factor 10 per cut edge
        # and 1 otherwise; red vanishes if there is any cut edge.
        numerator += (0 if cut else red_if_uncut) + 10**cut
    return Fraction(numerator, (1 << (n - 1)) * 10**m)


def verify(n, edges, proposed):
    # Independent evaluation from the definition, without cut counts or symmetry.
    if not edges or len(set(edges)) != len(edges) or any(
        not 0 <= u < v < n for u, v in edges
    ):
        raise ValueError("invalid simple graph")
    w = tuple(tuple(map(Fraction, row)) for row in MATRIX)
    if any(not 0 <= w[i][j] <= 1 or w[i][j] != w[j][i]
           for i in range(2) for j in range(2)):
        raise ValueError("invalid graphon matrix")

    total = Fraction(0)
    # Stream assignments with replacement: independent vertices may share a block.
    for x in product(range(2), repeat=n):
        tick()
        red = blue = Fraction(1)
        for u, v in edges:
            tick()
            p = w[x[u]][x[v]]
            red *= p
            blue *= 1 - p
        total += red + blue
    value = total / (1 << n)
    bound = Fraction(2, 1 << len(edges))
    if value != proposed:
        raise ValueError("cut computation and direct expectation disagree")
    # Read "at least" literally: equality is not a refutation.
    if value >= bound:
        raise ValueError("candidate does not strictly violate the bound")
    return {
        "n": n, "edges": edges, "W": {"blocks": BLOCKS, "matrix": MATRIX},
        "expectation": str(value), "bound": str(bound),
    }


def connected(n, edges):
    reached = {0}
    while len(reached) < n:
        tick()
        previous = len(reached)
        for u, v in edges:
            tick()
            if u in reached or v in reached:
                reached.update((u, v))
        if len(reached) == previous:
            return False
    return True


def extended_cases():
    # One admissible (H,W) refutes the universal claim. Connectedness is only
    # a search filter, to avoid extending the known graph by isolated vertices.
    # These sizes are ordered by the per-graph work m * 2**(n-1).
    for n, first_m in ((4, 5), (5, 4)):
        tick()
        pairs = tuple(combinations(range(n), 2))
        for m in range(first_m, len(pairs) + 1):
            tick()
            for edges in combinations(pairs, m):
                tick()
                if connected(n, edges):
                    yield n, edges


def main():
    tested = 0
    paw_verified = False
    status, witness, note = "none_found", None, "No witness was verified."
    try:
        paw = ((0, 1), (1, 2), (0, 2), (0, 3))
        score = cut_score(4, paw)
        if score != Fraction(617, 5000):
            raise ValueError("supplied paw calibration failed")
        witness = verify(4, paw, score)
        paw_verified = True
        status, note = "counterexample", "Only the supplied paw was verified."

        for n, edges in extended_cases():
            tick()
            score = cut_score(n, edges)
            tested += 1
            if score < Fraction(1, 1 << (len(edges) - 1)):
                witness = verify(n, edges, score)
                note = (f"Direct summation over all {1 << n} assignments gives "
                        f"{score} < {witness['bound']}.")
                break
    except TimeoutError:
        note = "The search stopped at its internal wall-time limit."
    except (ValueError, ArithmeticError) as exc:
        status, witness, note = "error", None, f"Exact computation failed: {exc}."

    checked = (
        "W=9/10 within two equal blocks and 0 across; supplied paw "
        f"{'verified' if paw_verified else 'not verified'}; first {tested} "
        "connected labelled graphs in the sequence n=4 with m=5..6, then n=5 "
        "with m=4..10, by increasing m within each n and lexicographic order "
        "of sorted edge lists (0<=u<v<n) within each (n,m)"
    )
    print(json.dumps({"status": status, "checked": checked,
                      "witness": witness, "note": note}))


if __name__ == "__main__":
    main()
```
