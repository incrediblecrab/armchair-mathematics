```python
import json
from collections import Counter
from itertools import combinations, permutations, product
from math import prod

WITNESS = '{"m": 2, "I": [0, 1], "J": [1, 2], "y_exponents": [1, 1], "q_exponents": [2, 2], "coefficient": -2}'


def cycle_lengths(f):
    # Each weak component has one cycle. An orbit that reaches a finished
    # vertex belongs to a component whose cycle was already counted.
    finished = set()
    lengths = []
    for v in range(len(f)):
        pos = {}
        while v not in finished and v not in pos:
            pos[v] = len(pos)
            v = f[v]
        if v in pos:
            lengths.append(len(pos) - pos[v])
        finished.update(pos)
    return lengths


def psi(n, m):
    coeffs = Counter()
    # For n = 0 the empty map has one empty coloring, giving Psi_0 = 1.
    for f in product(range(n), repeat=n):
        lengths = cycle_lengths(f)
        for colors in product(range(m), repeat=len(lengths)):
            exp = [0] * (2 * m)
            for k, color in zip(lengths, colors):
                exp[color] += 1
                exp[m + color] += k
            coeffs[tuple(exp)] += 1
    return coeffs


def valid_indices(indices):
    return (all(type(i) is int and i >= 0 for i in indices)
            and all(a < b for a, b in zip(indices, indices[1:])))


def check(w):
    m, rows, cols = w["m"], w["I"], w["J"]
    r = len(rows)
    if not (type(m) is int and m >= 1 and r == len(cols) and r >= 1
            and valid_indices(rows) and valid_indices(cols)):
        return {"refutes": False, "reason": "The witness specifies an inadmissible minor."}

    y, q = w["y_exponents"], w["q_exponents"]
    if not (len(y) == len(q) == m and all(type(e) is int and e >= 0 for e in y + q)):
        return {"refutes": False, "reason": "The witness specifies an invalid monomial."}
    target = tuple(y + q)

    entries = {n: psi(n, m) for n in {i + j for i in rows for j in cols}}
    coefficient = 0
    for p in permutations(range(r)):
        sign = (-1) ** sum(a > b for a, b in combinations(p, 2))
        factors = [entries[rows[a] + cols[b]].items() for a, b in enumerate(p)]
        for terms in product(*factors):
            exponents, counts = zip(*terms)
            if tuple(map(sum, zip(*exponents))) == target:
                coefficient += sign * prod(counts)

    comparison = "as reported" if coefficient == w["coefficient"] else "contrary to the report"
    return {"refutes": coefficient < 0,
            "reason": f"The specified monomial has determinant coefficient {coefficient}, {comparison}."}


if __name__ == "__main__":
    print(json.dumps(check(json.loads(WITNESS))))
```
