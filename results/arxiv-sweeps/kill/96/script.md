```python
import json
import time
from itertools import combinations

DEADLINE = time.monotonic() + 870
D = 6  # First dimension beyond the reported range.
NVERT = 2 * D
NEDGE = D * (2 * D - 1)
Q = 1 << D  # Number of vectors, not the field order.


def tick():
    if time.monotonic() >= DEADLINE:
        raise TimeoutError


def find_probes(a, b):
    # For either labeling, the three edge masks of a triangle XOR to zero.
    # Their evaluations on a common vector thus cannot all be 1 in F_2.
    t, u = [], []
    f_on_u = g_on_t = 1
    for i, j in combinations(range(NVERT), 2):
        tick()
        m, n = a[i] ^ a[j], b[i] ^ b[j]
        if not m or not n:
            return None  # One form has an identically zero factor.
        x, y = m & -m, n & -n
        t.append(x)
        u.append(y)
        # Each probe gives 1 on its own form. Test the cross evaluations.
        f_on_u *= int(bool(m & y))
        g_on_t *= int(bool(n & x))
    return None if f_on_u * g_on_t else (t, u)


def verify(a, b, probes, progress):
    # Independent verifier: evaluate the defining dot products coordinate
    # by coordinate, without using the XOR identity or the unit-probe shortcut.
    def factor(labels, i, j, v):
        return sum(
            (((labels[i] >> r) & 1) + ((labels[j] >> r) & 1)) * ((v >> r) & 1)
            for r in range(D)
        ) % 2

    for seq, size in ((a, NVERT), (b, NVERT), (probes[0], NEDGE),
                      (probes[1], NEDGE)):
        if len(seq) != size or any(not 0 <= v < Q for v in seq):
            raise ValueError("vector encoding or sequence length outside the domain")

    # Each edge factor is linear in its own input, so each product induces
    # a linear map on the tensor power. A zero triangle product forces zero
    # for every assignment on the other edges.
    for i, j, k in combinations(range(NVERT), 3):
        tick()
        for v in range(Q):
            tick()
            for labels in (a, b):
                if (factor(labels, i, j, v) * factor(labels, i, k, v)
                        * factor(labels, j, k, v)):
                    raise ValueError(f"nonvanishing triangle {(i+1, j+1, k+1)}, mask {v}")
            progress["rows"] += 1

    columns = []
    for tensor in probes:
        f = g = 1
        for e, (i, j) in enumerate(combinations(range(NVERT), 2)):
            tick()
            f *= factor(a, i, j, tensor[e])
            g *= factor(b, i, j, tensor[e])
        columns.append((f, g))
        progress["columns"] += 1

    (f0, g0), (f1, g1) = columns
    if (f0 * g1 - f1 * g0) % 2 == 0:
        raise ValueError("direct evaluation matrix is singular over F_2")
    return [[f0, f1], [g0, g1]]


def main():
    # Strict reading: "every field" includes the smallest field F_2, and
    # the common vector ranges over V itself, not over scalar extensions.
    a = list(range(NVERT))
    screened = 0
    verifying = None
    progress = {"rows": 0, "columns": 0}
    status, witness = "none_found", None
    note = "No screened pair yielded independent forms on the chosen probes."

    try:
        for p, q in combinations(range(1, NVERT), 2):
            tick()
            b = a.copy()
            b[p], b[q] = b[q], b[p]
            probes = find_probes(a, b)
            screened += 1
            if probes is None:
                continue

            verifying = (p, q)
            matrix = verify(a, b, probes, progress)
            witness = {
                "d": D,
                "field": "F_2",
                "encoding": "Bit r of a mask is coordinate r, starting at bit 0.",
                "labels_F": a,
                "labels_G": b,
                "definition": (
                    "For either label list L, set a_i=L[i-1] for vertices i=1,...,12. "
                    "On pure tensors take the product over i<j of (a_i+a_j) dot v_ij "
                    "in F_2, and extend linearly."
                ),
                "probe_edge_order": "Lexicographic (i,j), 1 <= i < j <= 12.",
                "probe_tensors": probes,
                "evaluation_matrix_rows_F_G": matrix,
            }
            status = "counterexample"
            note = "Both forms satisfy triangle vanishing, and their invertible evaluation matrix proves independence over F_2."
            break
    except TimeoutError:
        status, witness = "none_found", None
        note = "The time limit was reached before a counterexample was certified."
    except Exception as exc:
        status, witness = "error", None
        note = f"{type(exc).__name__}: {exc}."

    checked = (
        f"d=6, k=F_2, V=F_2^6 only; base labels 0,...,11; screened the first "
        f"{screened} swaps (p,q) of label values in lexicographic order, 1<=p<q<=11"
    )
    if verifying is not None:
        checked += (
            f"; for swap {verifying}, directly checked the first {progress['rows']}/14080 "
            f"(triangle, common mask) pairs for both forms in lexicographic triangle "
            f"then ascending mask order, and evaluated both forms on the first "
            f"{progress['columns']}/2 probes"
        )
    print(json.dumps({"status": status, "checked": checked, "witness": witness, "note": note}))


if __name__ == "__main__":
    main()
```
