```python
import json
import time
from collections import deque

DEADLINE = time.monotonic() + 870
REPORTED = {3, 6, 7, 10, 11, 14, 15, 19, 199, 207, 243, 294, 303, 327, 403}


def tick():
    if time.monotonic() >= DEADLINE:
        raise TimeoutError


def step(s):
    return s[1:] + ((s[-1] + s[0] ** 2) % 3,)


def inspect(k):
    seed = (0,) * (k - 1) + (1,)
    slow = step(seed)
    fast = step(slow)
    while slow != fast:
        tick()
        slow, fast = step(slow), step(step(fast))

    # The meeting state is on the cycle. Its least period is four iff
    # four steps fix it and two steps do not.
    half = step(step(slow))
    if half == slow or step(step(half)) != slow:
        return None

    # State t starts at x_(t+1), so the cycle-entry time is exactly mu.
    s = seed
    mu = 0
    while s != slow:
        tick()
        s, slow = step(s), step(slow)
        mu += 1

    g = (k + 2) // 4
    # Any later periodic-tail start has an equivalent eligible start
    # among the first four indices from max(k+1, mu+1).
    last_start = max(k + 1, mu + 1) + 3
    previous_zero = None
    gaps = 0
    s = seed
    for n in range(k + 1, last_start + 4 * g + 1):
        tick()
        s = step(s)
        if s[-1] == 0:
            gaps = gaps + 1 if previous_zero == n - 4 else 0
            previous_zero = n
            if gaps == g:
                return mu, n

    # A nonconstant four-cycle has three increments of 1 and one of 0
    # (their sum is 0 mod 3), hence exactly one zero among its four terms.
    raise ArithmeticError("no eligible zero window in a period-four tail")


def verify(k, mu, z):
    if k < 2 or k % 4 not in (2, 3) or mu < 0 or z - mu == 6:
        raise ArithmeticError("not an in-domain numerical refutation")

    g, rem = divmod(k - 1, 4)
    g += int(rem != 0)
    span = 4 * g
    window = deque(maxlen=span + 1)  # Holds at least k terms.
    cycle = []
    last_bad = 0
    first = None

    # Regenerate individual terms directly, independently of the state search.
    # Strict reading: indices start at 1, n > mu, r >= k+1, both endpoints included.
    for n in range(1, max(z, mu + k + 4) + 1):
        tick()
        x = int(n == k) if n <= k else (window[-1] + window[-k] ** 2) % 3
        if n > 4 and x != window[-4]:
            last_bad = n - 4
        window.append(x)
        if mu < n <= mu + 4:
            cycle.append(x)
        if first is None and k + 1 + span <= n <= z:
            for offset, value in enumerate(window):
                tick()
                if (value == 0) != (offset % 4 == 0):
                    break
            else:
                first = n

    # The k equalities after mu force all later ones by the recurrence.
    # A mismatch at mu, unless mu is zero, proves minimality.
    if last_bad != mu or first != z:
        raise ArithmeticError("direct check disagrees on mu or the first endpoint")
    for d in (1, 2, 3):
        if all(cycle[i] == cycle[(i + d) % 4] for i in range(4)):
            raise ArithmeticError("a smaller eventual period exists")

    return {"k": k, "least_eventual_period": 4, "mu": mu, "cycle": cycle,
            "G": g, "r": z - span, "z": z, "z_minus_mu": z - mu}


def main():
    checked = []

    def result(status, note, witness=None):
        covered = "k = " + ", ".join(map(str, checked)) if checked else "No completed k"
        return {"status": status, "checked": covered, "witness": witness, "note": note}

    try:
        # Increasing k orders cases by state-space size, starting with omitted k=2.
        for k in range(2, 512):
            tick()
            if k % 4 not in (2, 3) or k in REPORTED:
                continue
            case = inspect(k)
            if case is not None:
                mu, z = case
                if z - mu != 6:
                    witness = verify(k, mu, z)
                    checked.append(k)
                    return result("counterexample", f"At k = {k}, z - mu is {z - mu}, not 6.", witness)
            checked.append(k)
    except TimeoutError:
        return result("none_found", "The time budget expired; only completed cases are listed.")
    except ArithmeticError as exc:
        return result("error", f"Exact computation failed at k = {k}: {exc}.")
    return result("none_found", "No counterexample occurred among the listed cases.")


if __name__ == "__main__":
    print(json.dumps(main()))
```
