```python
#!/usr/bin/env python3
import time

START = time.monotonic()

import json
from bisect import bisect_right

CASES = (
    (3, 12, 7, 81),
    (3, 12, 11, 81),
    (4, 6, 5, 27),
    (7, 12, 11, 27),
    (8, 18, 15, 243),
)
MOD = 243  # Every requested divisor divides this modulus.
# No numerical verification range was reported. This covers n <= 4096
# for every progression, and goes farther for progressions of smaller degree.
MAX_M = 18 * 4096 + 15
SEARCH_END = START + 600
VERIFY_END = START + 875


class Deadline(Exception):
    pass


def guard(end):
    if time.monotonic() >= end:
        raise Deadline


def coefficient_rows(np):
    # Strict reading: r identical copies in one component give r choices
    # when r > 0, and absence gives one choice. Components are ordered.
    # With x=q^t the local factor is
    # 1+x/(1-x)^2 = (1-x^6)/((1-x)(1-x^2)(1-x^3)).
    # Thus F=E6/(E1 E2 E3), where Ed=prod_{t>=1}(1-q^(d*t)).
    # Factors of degree above the current degree cannot affect it.
    offsets, signs = [], []
    j = 1
    while True:
        guard(SEARCH_END)
        g = j * (3 * j - 1) // 2
        if g > MAX_M:
            break
        for p in (g, g + j):
            if p <= MAX_M:
                offsets.append(p)
                signs.append(-1 if j % 2 else 1)
        j += 1

    powers = np.array(offsets, dtype=np.int64)
    signs = np.array(signs, dtype=np.int64)

    def tail(table, d, m):
        # Euler's pentagonal theorem: [q^m](Ed-1)*table, columnwise.
        h = bisect_right(offsets, m // d)
        return signs[:h] @ table[m - d * powers[:h]]

    # Column j of f holds F^j. Auxiliary columns satisfy
    # E1*v_j = E6*f_j, E2*w_j = v_j, E3*f_{j+1} = w_j.
    # Each Ed has constant term 1, so division needs no modular inverse.
    f = np.zeros((MAX_M + 1, 9), dtype=np.int64)
    v = np.empty((MAX_M + 1, 8), dtype=np.int64)
    w = np.empty_like(v)
    f[0] = v[0] = w[0] = 1
    lower, upper = f[:, :-1], f[:, 1:]

    for m in range(1, MAX_M + 1):
        guard(SEARCH_END)
        dv = tail(lower, 6, m) - tail(v, 1, m)
        tw = tail(w, 2, m)
        tf = tail(upper, 3, m)
        # Each tail is a signed sum of at most len(offsets) residues.
        for j in range(8):
            v[m, j] = (f[m, j] + dv[j]) % MOD
            w[m, j] = (v[m, j] - tw[j]) % MOD
            f[m, j + 1] = (w[m, j] - tf[j]) % MOD
        yield m, f[m]


def direct_residue(np, k, m, divisor):
    # Independent DP from the definition. ways[r] counts the choices for
    # r copies of ONE size distributed among the ordered components.
    ways = np.zeros(m + 1, dtype=np.int64)
    ways[0] = 1
    for _ in range(k):
        guard(VERIFY_END)
        # A new component with i>0 copies has i possible designations.
        # Two prefix sums give sum_{i=1}^r i*old_ways[r-i].
        extra = ways[:-1].cumsum().cumsum()
        ways[1:] = (ways[1:] + extra) % divisor

    dp = np.zeros(m + 1, dtype=np.int64)
    dp[0] = 1
    for size in range(1, m + 1):
        guard(VERIFY_END)
        old = dp[:m + 1 - size].copy()
        # Leaving dp in place initially accounts for zero copies.
        for r in range(1, m // size + 1):
            guard(VERIFY_END)
            if ways[r]:
                shift = r * size
                dp[shift:] += ways[r] * old[:m + 1 - shift]
        dp[size:] %= divisor

    # Prefix sums above are bounded by MOD*(m+1)^2, and each unreduced
    # dp entry by MOD + m*MOD^2; both fit in int64 at MAX_M.
    return int(dp[m])


def run():
    last = [-1] * len(CASES)
    verifying = False

    def result(status, note, witness=None):
        checked = "; ".join(
            f"(k,a,b,D)=({k},{a},{b},{d}): "
            + (f"all integers 0<=n<={end}" if end >= 0 else "no n")
            for (k, a, b, d), end in zip(CASES, last)
        )
        return dict(status=status, checked=checked, witness=witness, note=note)

    try:
        import numpy as np

        # Increasing total size first, then increasing k at a shared size.
        for m, row in coefficient_rows(np):
            guard(SEARCH_END)
            for i, (k, a, b, d) in enumerate(CASES):
                if m < b or (m - b) % a:
                    continue
                n = (m - b) // a
                residue = int(row[k]) % d
                if residue:
                    verifying = True
                    independent = direct_residue(np, k, a * n + b, d)
                    if independent != residue:
                        return result(
                            "error",
                            f"At k={k} and m={m}, the search gave residue "
                            f"{residue} modulo {d} but the direct count gave {independent}.",
                        )
                    last[i] = n
                    return result(
                        "counterexample",
                        "The direct count independently confirmed the nonzero residue.",
                        dict(k=k, a=a, b=b, n=n, m=m, D=d, residue=residue),
                    )
                last[i] = n
        return result("none_found", "Every coefficient in the reported ranges had zero residue.")
    except Deadline:
        if verifying:
            return result("error", "The verification deadline expired before the candidate was confirmed.")
        return result("none_found", "The search deadline expired with no failure in the reported ranges.")
    except ImportError:
        return result("error", "NumPy could not be imported.")
    except MemoryError:
        return result("error", "Memory allocation failed before the computation finished.")


if __name__ == "__main__":
    print(json.dumps(run()))
```
