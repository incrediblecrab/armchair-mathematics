```python
import json
import time
from collections import Counter
from itertools import product
from math import comb, factorial

DEADLINE = time.monotonic() + 840


def check_time():
    if time.monotonic() >= DEADLINE:
        raise TimeoutError


def next_moment(psi):
    """Compute Psi_n with exponent tuples ordered as (y1, y2, q1, q2)."""
    n = len(psi)
    result = Counter()
    for b in range(1, n + 1):
        check_time()
        # Choose the component containing label 1. On b given labels,
        # the cycle and its rooted forest have (b-1)! b^(b-k)/(b-k)! choices.
        subsets = comb(n - 1, b - 1)
        for k in range(1, b + 1):
            count = subsets * (factorial(b - 1) // factorial(b - k)) * b ** (b - k)
            for (y1, y2, q1, q2), c in psi[n - b].items():
                result[y1 + 1, y2, q1 + k, q2] += count * c
                result[y1, y2 + 1, q1, q2 + k] += count * c
    return result


def multiply(p, q):
    result = Counter()
    for u, a in p.items():
        check_time()
        for v, b in q.items():
            result[tuple(x + y for x, y in zip(u, v))] += a * b
    return result


def direct_terms(n):
    """Yield one monomial per actual map and component coloring."""
    for f in product(range(n), repeat=n):
        check_time()
        cycles = set()
        for vertex in range(n):
            path = []
            while vertex not in path:
                path.append(vertex)
                vertex = f[vertex]
            # Two vertices are in the same component iff they reach the same cycle.
            cycles.add(frozenset(path[path.index(vertex):]))
        lengths = tuple(map(len, cycles))
        for colors in product((0, 1), repeat=len(lengths)):
            q1 = sum(k for k, color in zip(lengths, colors) if color == 0)
            yield colors.count(0), colors.count(1), q1, sum(lengths) - q1


def direct_product_coefficient(a, b, target):
    right = Counter(direct_terms(b))
    return sum(right[tuple(t - x for t, x in zip(target, left))]
               for left in direct_terms(a))


def search(checked):
    psi = [Counter({(0, 0, 0, 0): 1})]
    # Order by largest moment index, then by total labels in each product.
    # Up to transposition, every 2x2 minor has this form with 1 <= d <= e.
    for n in range(1, 5):
        psi.append(next_moment(psi))
        for s in range(n - 1):
            for d in range(1, (n - s) // 2 + 1):
                e = n - s - d
                det = multiply(psi[s], psi[n])
                det.subtract(multiply(psi[s + d], psi[s + e]))
                target = min((u for u, c in det.items() if c < 0), default=None)
                checked.append((s, d, e))
                if target is None:
                    continue

                I, J = [0, d], [s, s + e]
                diag = direct_product_coefficient(I[0] + J[0], I[1] + J[1], target)
                off = direct_product_coefficient(I[0] + J[1], I[1] + J[0], target)
                if diag - off != det[target] or diag >= off:
                    return "error", None, "Direct enumeration did not verify the candidate."

                witness = {
                    "m": 2, "I": I, "J": J,
                    "y_exponents": target[:2], "q_exponents": target[2:],
                    "coefficient": diag - off,
                }
                return ("counterexample", witness,
                        f"Direct enumeration gives {diag} - {off} = {diag - off} for this monomial.")
    return "none_found", None, "No negative coefficient occurred in the searched minors."


if __name__ == "__main__":
    checked = []
    try:
        status, witness, note = search(checked)
    except TimeoutError:
        status, witness, note = "none_found", None, "No counterexample was verified before the time cutoff."
    print(json.dumps({
        "status": status,
        "checked": f"m=2, all coefficients of minors I=(0,d), J=(s,s+e) for (s,d,e) in {checked}",
        "witness": witness,
        "note": note,
    }))
```
