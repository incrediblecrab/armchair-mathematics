```python
import json
import time
from collections import Counter
from itertools import combinations
from math import factorial, gcd

R_MIN, R_MAX, N_MAX = 13, 24, 150
START = time.monotonic()
SEARCH_END = START + 850
VERIFY_END = START + 885


class TimeUp(Exception):
    pass


def check_time(deadline):
    if time.monotonic() >= deadline:
        raise TimeUp


def ordered_cases():
    cases = []
    for r in range(R_MIN, R_MAX + 1):
        check_time(SEARCH_END)
        ways = [1] + [0] * N_MAX
        for m in range(r + 1, N_MAX + 1):
            for n in range(m, N_MAX + 1):
                ways[n] += ways[n - m]
        cases.extend((ways[n], n, r) for n in range(r + 2, N_MAX + 1))
    # Cheapest first by exact number of partitions to enumerate.
    # Increasing a largest part is injective, so each r visits n in order.
    return sorted(cases)


def partitions(total, least):
    yield (total,)
    for m in range(least, total // 2 + 1):
        for tail in partitions(total - m, m):
            yield (m,) + tail


def screen(r, n, expected, fact):
    groups = {}
    containing = [0] * (n + 1)
    total = seen = 0

    for seen, parts in enumerate(partitions(n, r + 1), 1):
        if seen % 512 == 0:
            check_time(SEARCH_END)
        multiplicities = Counter(parts)
        z = 1
        for m, b in multiplicities.items():
            z *= m**b * fact[b]
        count, remainder = divmod(fact[n], z)
        if remainder:
            raise ArithmeticError("nonintegral cycle-type count")

        P = tuple(sorted(multiplicities))
        groups[P] = groups.get(P, 0) + count
        total += count
        for m in P:
            containing[m] += count

    if seen != expected:
        raise ArithmeticError("partition enumeration disagrees with partition DP")

    G = 0
    for k in range(r + 1, n + 1):
        G = gcd(G, total - containing[k])
    if G == 0:
        raise ArithmeticError("zero singleton gcd despite an allowed n-cycle")

    # Avoidance counts are subset sums of F_P, and integer Mobius inversion
    # recovers each F_P from those counts. Thus their gcds coincide.
    for i, (P, F) in enumerate(groups.items()):
        if i % 512 == 0:
            check_time(SEARCH_END)
        if F % G:
            return G, P, F
    return None


def verify(r, n, claimed_G, P, claimed_F):
    check_time(VERIFY_END)
    universe = set(range(1, n + 1))
    short = set(range(1, r + 1))
    if not P or tuple(sorted(set(P))) != P or not set(P) <= universe - short:
        raise ValueError("invalid candidate support")

    # Count directly by the cycle containing the least remaining label.
    # weight[t][m] orders its m-1 companions chosen from t-1 other labels.
    weight = [[0] * (t + 1) for t in range(n + 1)]
    for t in range(1, n + 1):
        weight[t][1] = 1
        for m in range(2, t + 1):
            weight[t][m] = weight[t][m - 1] * (t - m + 1)

    def avoidance_count(forbidden):
        check_time(VERIFY_END)
        allowed = sorted(universe - forbidden)
        a = [1] + [0] * n
        for t in range(1, n + 1):
            for m in allowed:
                if m > t:
                    break
                a[t] += weight[t][m] * a[t - m]
        return a[n]

    G = 0
    for k in range(r + 1, n + 1):
        G = gcd(G, avoidance_count(short | {k}))
    if G <= 0 or G != claimed_G:
        raise ArithmeticError("independent singleton gcd disagrees")

    # Recover the exact-support count independently, retaining an actual
    # forbidden set whose avoidance count refutes equality from the definition.
    F = 0
    bad = None
    for size in range(len(P) + 1):
        sign = (-1) ** (len(P) - size)
        for allowed in combinations(P, size):
            S = universe.difference(allowed)
            a = avoidance_count(S)
            F += sign * a
            if bad is None and a % G:
                bad = (sorted(S), a)

    if F != claimed_F or F % G == 0 or bad is None:
        raise ArithmeticError("independent avoidance counts do not confirm the witness")
    S, a = bad
    return {
        "r": r, "n": n, "G": str(G), "P": list(P), "F_P": str(F),
        "S": S, "a_S": str(a),
    }


def run():
    last = {r: r + 1 for r in range(R_MIN, R_MAX + 1)}

    def result(status, note, witness=None):
        if all(n == N_MAX for n in last.values()):
            checked = f"{R_MIN}<=r<={R_MAX}, r+2<=n<={N_MAX}, all integer pairs"
        else:
            checked = "; ".join(
                f"r={r}: {r + 2}<=n<={n}"
                for r, n in sorted(last.items()) if n >= r + 2
            ) or "no completed pairs"
        return {"status": status, "checked": checked, "witness": witness, "note": note}

    where = "during setup"
    try:
        fact = [factorial(i) for i in range(N_MAX + 1)]
        for expected, n, r in ordered_cases():
            check_time(SEARCH_END)
            where = f"at r={r}, n={n}"
            if n != last[r] + 1:
                raise RuntimeError("noncontiguous per-r search order")
            candidate = screen(r, n, expected, fact)
            if candidate is not None:
                try:
                    witness = verify(r, n, *candidate)
                except TimeUp:
                    return result("error", f"Independent verification timed out {where}.")
                last[r] = n
                return result(
                    "counterexample",
                    "The independently recomputed G does not divide the avoidance count for S.",
                    witness,
                )
            last[r] = n
    except TimeUp:
        return result("none_found", "The search time budget expired with no violation in the completed pairs.")
    except (ArithmeticError, MemoryError, RuntimeError, ValueError) as exc:
        return result("error", f"Search failed {where}: {str(exc) or type(exc).__name__}.")
    return result("none_found", "For every checked pair, G divides every exact-support count.")


if __name__ == "__main__":
    print(json.dumps(run(), separators=(",", ":")))
```
