```python
#!/usr/bin/env python3
import json
import time
from fractions import Fraction
from itertools import combinations

DEADLINE = time.monotonic() + 870
C5 = ((0, 1), (0, 4), (1, 2), (2, 3), (3, 4))


class TimeBudgetExpired(Exception):
    pass


def tick():
    if time.monotonic() >= DEADLINE:
        raise TimeBudgetExpired


def graphs():
    tick()
    yield 5, C5
    for n in (4, 5, 6):
        pairs = tuple(combinations(range(n), 2))
        for size in range(len(pairs) + 1):
            for edges in combinations(pairs, size):
                tick()
                if (n, edges) != (5, C5):
                    yield n, edges


def rref_codes(n):
    # Leftmost pivots are fixed; only nonpivot entries right of a pivot vary.
    for k in range(n + 1):
        for pivots in combinations(range(n), k):
            tick()
            slots = [(i, 1 << j) for i, p in enumerate(pivots)
                     for j in range(p + 1, n) if j not in pivots]
            for assignment in range(1 << len(slots)):
                tick()
                rows = [1 << p for p in pivots]
                for t, (i, bit) in enumerate(slots):
                    if assignment & (1 << t):
                        rows[i] |= bit
                yield rows


def rank(vectors):
    basis = {}
    for v in vectors:
        while v:
            h = v.bit_length()
            if h not in basis:
                basis[h] = v
                break
            v ^= basis[h]
    return len(basis)


def rank_match(n, adj, rows):
    # Both states are pure: complements have equal entropy, empty/full have zero.
    full = (1 << n) - 1
    for size in range(1, n // 2 + 1):
        for part in combinations(range(n), size):
            tick()
            a = sum(1 << i for i in part)
            b = full ^ a
            graph_bits = rank(adj[i] & b for i in part)
            css_bits = rank(r & a for r in rows) + rank(r & b for r in rows) - len(rows)
            if graph_bits != css_bits:
                return False
    return True


# Strict reading: same prime, labels and entropy scale, on every union.
# Even allowing arbitrary CSS block lengths does not enlarge this search:
# in block V_i choose a basis adapted to D_i = C intersect V_i inside
# P_i = projection_i(C). Outside P_i the coordinates are fixed |0>'s.
# Components in D_i can be subtracted independently from any codeword,
# so D_i splits off as local |+>'s. These local basis changes and pure
# factors preserve all cut entropies. The remaining length is
# dim(P_i) - dim(D_i) = S(i) in bits, by the CSS cut formula.
# Here S(i) <= 1; pad a zero-length block with |0> to get one bit per label.


def weight(x):
    return bin(x).count("1")


def submasks(mask):
    s = mask
    while True:
        tick()
        yield s
        if s == 0:
            return
        s = (s - 1) & mask


def parity_codes(n, i=0, free=0, equations=()):
    # Independent enumeration by projections onto successive prefixes.
    # Dropping the newest bit has either a full one-bit kernel (free bit)
    # or zero kernel (the bit is a unique linear function of prior free bits).
    tick()
    if i == n:
        yield equations, 1 << weight(free)
        return
    bit = 1 << i
    yield from parity_codes(n, i + 1, free | bit, equations)
    for selector in submasks(free):
        yield from parity_codes(n, i + 1, free, equations + (bit | selector,))


def reduced_purity(n, a, amplitude, norm_squared):
    # Direct partial trace of the real, integer-amplitude wavefunction.
    # Stream individual matrix entries; neither state nor matrix is stored.
    b = ((1 << n) - 1) ^ a
    total = 0
    for x in submasks(a):
        for y in submasks(a):
            entry = sum(amplitude(x | z) * amplitude(y | z) for z in submasks(b))
            total += entry * entry
    return Fraction(total, norm_squared * norm_squared)


def direct_match(n, edges, equations, words):
    links = tuple((1 << i) | (1 << j) for i, j in edges)

    def graph_amplitude(x):
        # Flipping bit i gives exactly the Z phase from its neighbors.
        # Thus all commuting X_i prod_{j~i} Z_j fix this state; their
        # distinct X pivots give n independent generators and uniqueness.
        return 1 - 2 * (sum((x & link) == link for link in links) % 2)

    def css_amplitude(x):
        return int(all(weight(x & h) % 2 == 0 for h in equations))

    # Purity decides von Neumann entropy exactly here: a stabilizer state's
    # projector is its stabilizer group average. Partial trace retains just
    # the subgroup supported on the retained side, giving a scalar times a
    # projector. Hence S = -log2(purity). This also applies to |C>, fixed by
    # all X_c for c in C and Z_d for d in its orthogonal complement.
    for a in range(1, (1 << n) - 1):
        tick()
        if 2 * weight(a) <= n:
            if (reduced_purity(n, a, graph_amplitude, 1 << n) !=
                    reduced_purity(n, a, css_amplitude, words)):
                return False
    return True


def main():
    completed = compared = independently_excluded = 0
    last = "none"
    status, witness = "none_found", None
    note = "Every graph in the specified search had a matching binary CSS state."
    try:
        for n, edges in graphs():
            last = f"n={n}, edges={edges}"
            compared = independently_excluded = 0
            adj = [0] * n
            for i, j in edges:
                adj[i] |= 1 << j
                adj[j] |= 1 << i

            for rows in rref_codes(n):
                tick()
                matched = rank_match(n, adj, rows)
                compared += 1
                if matched:
                    break
            else:
                for equations, words in parity_codes(n):
                    tick()
                    if direct_match(n, edges, equations, words):
                        raise ArithmeticError("direct verification found a matching CSS code")
                    independently_excluded += 1
                if independently_excluded != compared:
                    raise ArithmeticError("independent subspace enumeration counts disagree")

                witness = {
                    "p": 2,
                    "state": "graph state with all stabilizer signs positive",
                    "qudits_per_labeled_system": [1] * n,
                    "edges_0_based": edges,
                }
                status = "counterexample"
                note = "Exact reduced-state purities exclude every compressed CSS code, so extra local qubits cannot realize this vector either."
                completed += 1
                break
            completed += 1
    except TimeBudgetExpired:
        status, witness = "none_found", None
        note = "The time budget expired before a counterexample was independently verified."
    except Exception as exc:
        status, witness = "error", None
        note = f"Computation failed with {type(exc).__name__}: {exc}."

    checked = (
        f"p=2, one input qubit per label: {completed} completed graphs from the stream "
        "C5=(0,1,2,3,4,0) first, then n=4,5,6 by edge count and lexicographic "
        f"edge list, skipping the repeated C5; last graph entered: {last}; on it, "
        f"{compared} RREF codes compared and {independently_excluded} parity-description "
        "codes independently excluded, each count a prefix in generator order"
    )
    print(json.dumps({"status": status, "checked": checked, "witness": witness, "note": note}))


if __name__ == "__main__":
    main()
```
