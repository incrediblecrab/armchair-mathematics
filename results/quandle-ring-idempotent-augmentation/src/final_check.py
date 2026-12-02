#!/usr/bin/env python3
"""Gate for results/quandle-ring-idempotent-augmentation.

Setting (M. Elhamdadi, B. Nunez and M. Singh, arXiv:2207.09257v1): Conj(G) is the quandle x * y = y x y^-1 (page 2).
The integral quandle ring Z[Q] has basis e_x and product (sum a_x e_x)(sum b_y e_y) = sum a_x b_y e_{x*y}, and the
augmentation is eps(sum a_x e_x) = sum a_x (page 3). Conjecture 6.2 (page 15): every non-zero idempotent of Z[Q] has
augmentation 1.

Claim: in Z[Conj(A5)] the vector U below (coefficients on the 60 even permutations of {0,...,4}, in lexicographic
order of one-line notation, composed right to left) is a non-zero idempotent with augmentation 0.

Route A builds the operation table from permutation tuples and checks the quandle axioms; route B recomputes U*U with
sympy permutations and no table. Planted defects: one changed coefficient, and the opposite convention y^-1 x y, must
each break idempotence. Also checked: Conj(A5) is faithful and not medial, so it lies outside L. Ta's Theorem 6.7
(arXiv:2610.20306v1, page 12), which proves the conjecture when some retract Ret^n(Q) is medial. If the Lean data file
is present, its tables are compared with U. Standard library plus sympy. Exit 0 only if every check passes.
"""

import ast
import re
import sys
from itertools import permutations, product
from pathlib import Path

from sympy.combinatorics.named_groups import AlternatingGroup

U = [
    0, 0, 0, 2, 6, 7, -5, 0, 0, -6,
    -2, -2, 0, 0, 0, 3, 0, 0, 0, -1,
    0, 0, -2, 0, -1, 0, 0, 0, -5, 0,
    0, 0, 0, -2, 1, -1, 0, 3, 0, 6,
    7, 2, 0, 4, 0, 0, 0, 0, 0, -2,
    0, -2, -6, -2, 0, 0, 0, -1, 1, -2,
]
results = []


def check(name, cond):
    passed = bool(cond)
    results.append(passed)
    print(f"{'PASS' if passed else 'FAIL'}  {name}")
    return passed


def compose(p, q):
    return tuple(p[a] for a in q)


def square_a(table, u):
    out = [0] * len(u)
    for i, a in enumerate(u):
        for j, b in enumerate(u):
            out[table[i][j]] += a * b
    return out


def star_b(x, y):
    return (~y) * x * y


def opposite_b(x, y):
    return y * x * (~y)


def square_b(u, star):
    out = {}
    for x, a in u.items():
        for y, b in u.items():
            z = star(x, y)
            out[z] = out.get(z, 0) + a * b
    return {z: c for z, c in out.items() if c}


def medial_witness(t):
    for i, j, k, l in product(range(len(t)), repeat=4):
        lhs = t[t[i][j]][t[k][l]]
        rhs = t[t[i][k]][t[j][l]]
        if lhs != rhs:
            return (i, j, k, l), lhs, rhs
    return None


def check_lean(q):
    path = Path(__file__).resolve().parent.parent / "lean" / "QuandleRingIdempotent" / "Data.lean"
    try:
        text = path.read_text(encoding="utf-8")
    except FileNotFoundError:
        print("SKIP  Lean data (Data.lean absent)")
        return
    except (OSError, UnicodeError) as exc:
        check(f"Lean data readable: {exc}", False)
        return

    text = re.sub(r"--[^\n]*", "", text)
    flat = r"\[[0-9,\s()+-]*\]"
    nested = rf"\[\s*(?:{flat}\s*,\s*)*{flat}\s*,?\s*\]"
    specs = (
        ("Stab", r"List\s+Nat", flat, [i for i, a in enumerate(U) if a]),
        ("Ctab", r"List\s+Int", flat, [a for a in U if a]),
        ("Ptab", r"List\s*\(\s*List\s+Nat\s*\)", nested, [list(p) for p in q]),
    )
    for name, typ, shape, expected in specs:
        pattern = rf"^\s*def\s+{name}\s*:\s*{typ}\s*:=\s*({shape})"
        match = re.search(pattern, text, re.MULTILINE)
        if match is None:
            check(f"Lean {name}: declaration missing or malformed", False)
            continue
        try:
            actual = ast.literal_eval(match[1])
        except (ValueError, SyntaxError) as exc:
            check(f"Lean {name}: invalid list: {exc}", False)
            continue
        check(f"Lean {name} matches", actual == expected)


def main():
    points = range(5)
    q = [p for p in permutations(points)
         if sum(p[i] > p[j] for j in points for i in range(j)) % 2 == 0]
    if not check("A: |Q| = 60", len(q) == 60):
        return
    r = range(len(q))
    index = {p: i for i, p in enumerate(q)}
    inverses = [tuple(p.index(a) for a in points) for p in q]
    t = [[index.get(compose(y, compose(x, yi))) for y, yi in zip(q, inverses)]
         for x in q]
    if not check("A: closure", all(z is not None for row in t for z in row)):
        return
    check("A: idempotent quandle operation", all(t[i][i] == i for i in r))
    check("A: bijective right translations", all(len(set(col)) == len(q) for col in zip(*t)))
    check("A: right distributivity",
          all(t[t[i][j]][k] == t[t[i][k]][t[j][k]] for i, j, k in product(r, repeat=3)))

    if not check("A: one coefficient per permutation", len(U) == len(q)):
        return
    check("A: 27 nonzero coefficients", sum(a != 0 for a in U) == 27)
    check("A: augmentation zero", sum(U) == 0)
    check("A: U*U - U = 0", square_a(t, U) == U)

    group = sorted(AlternatingGroup(5).elements, key=lambda p: p.array_form)
    if not check("B: permutation ordering agrees", [tuple(p.array_form) for p in group] == q):
        return
    check("B: (~y)*x*y equals x^y", all(star_b(x, y) == (x ^ y) for x in group for y in group))
    u_b = {p: a for p, a in zip(group, U) if a}
    check("B: U*U = U", square_b(u_b, star_b) == u_b)

    changed = U.copy()
    changed[3] += 1
    changed_b = u_b.copy()
    changed_b[group[3]] += 1
    check("A: coefficient defect breaks idempotence", square_a(t, changed) != changed)
    check("B: coefficient defect breaks idempotence", square_b(changed_b, star_b) != changed_b)

    inv_index = [index[p] for p in inverses]
    opposite = [[row[j] for j in inv_index] for row in t]
    check("A: U fails under opposite conjugation", square_a(opposite, U) != U)
    check("B: U fails under opposite conjugation", square_b(u_b, opposite_b) != u_b)
    v = [0] * len(q)
    for i, j in enumerate(inv_index):
        v[j] = U[i]
    v_b = {~p: a for p, a in u_b.items()}
    check("A: V is idempotent under opposite conjugation", square_a(opposite, v) == v)
    check("B: V is idempotent under opposite conjugation", square_b(v_b, opposite_b) == v_b)

    check("Distinct right translations: Ret(Q) = Q", len(set(zip(*t))) == len(q))
    witness = medial_witness(t)
    if check("Q is not medial", witness is not None):
        indices, lhs, rhs = witness
        print(f"  (i, j, k, l) = {indices}: left index {lhs} != right index {rhs}")

    classes = sorted({frozenset(row) for row in t}, key=lambda c: (len(c), min(c)))
    sums = [sum(U[i] for i in c) for c in classes]
    for c, s in zip(classes, sums):
        print(f"  A5 class of index {min(c)}: size={len(c)}, sum={s}")
    check("A5 conjugacy class sizes", [len(c) for c in classes] == [1, 12, 12, 15, 20])
    check("U sums to zero on every A5 class", all(s == 0 for s in sums))
    check_lean(q)


if __name__ == "__main__":
    main()
    print(f"{sum(results)} of {len(results)} checks passed")
    sys.exit(0 if all(results) else 1)
