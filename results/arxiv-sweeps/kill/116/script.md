```python
import time

START = time.monotonic()
SEARCH_END = START + 820
VERIFY_END = START + 880

import json
from functools import lru_cache
from math import factorial


# Strict reading: n is the centre, n >= t+1, and there is no P_0.
# Treat the reported check as including centre 50 at depth 1 only.
# Search n+t <= 60 at depths 1..5, including centres 51..59 at depth 1.
MAX_SIZE = 60
MAX_DEPTH = 5


class Cutoff(Exception):
    pass


def poll(deadline=SEARCH_END):
    if time.monotonic() >= deadline:
        raise Cutoff


def base_polynomial(n, fact):
    out = [0] * (n + 1)
    lower = []  # Rows already chosen, bottom first.

    def prepend(s, dim, a):
        # Prepending a top row leaves the lower hooks unchanged. Its own
        # hooks are 1..(a+d) except for a+i-mu_i, i=1..d, with mu top first.
        num = fact[s + a] * dim
        for i, row in enumerate(reversed(lower), 1):
            if (i & 15) == 0:
                poll()
            num *= a + i - row
        q, rem = divmod(num, fact[s] * fact[a + len(lower)])
        if rem:
            raise ArithmeticError("nonintegral hook-length dimension")
        return q

    def visit(s, dim):
        poll()
        a = n - s
        full_dim = prepend(s, dim, a)
        # RSK pairs tableaux of this shape; the first row is the LIS length.
        out[a] += full_dim * full_dim
        for b in range(lower[-1] if lower else 1, a // 2 + 1):
            poll()
            next_dim = prepend(s, dim, b)
            lower.append(b)
            visit(s + b, next_dim)
            lower.pop()

    visit(0, 1)
    if sum(out) != fact[n]:
        raise ArithmeticError("base histogram does not sum to n factorial")
    return out


def transform(left, centre, right):
    out = [0] * max(len(left) + len(right) - 1, 2 * len(centre) - 1)
    for i, x in enumerate(left):
        poll()
        if x:
            for j, y in enumerate(right):
                if (j & 63) == 0:
                    poll()
                out[i + j] += x * y
    for i, x in enumerate(centre):
        poll()
        if x:
            out[2 * i] -= x * x
            twice = 2 * x
            for j in range(i + 1, len(centre)):
                if (j & 63) == 0:
                    poll()
                out[i + j] -= twice * centre[j]
    return out


def verify(t, n, j):
    """Independently count permutations by last-rank insertion, then use Cauchy sums."""
    if t < 1 or n < t + 1 or j < 0:
        raise ArithmeticError("candidate outside the conjecture domain")
    first, last = n - t, n + t
    leaves = 1 << t
    excess, deficit = j - leaves, n * leaves - j
    if min(excess, deficit) < 0:
        return 0

    # Every expanded term has 2^t base factors whose indices sum to n*2^t.
    # For exponent j, no factor's excess above its minimum degree, or deficit
    # from its maximum degree, can exceed the corresponding total.
    hist = {k: [0] * (k + 1) for k in range(first, last + 1)}
    batch_cap = 16384

    def extend(k, batch):
        poll(VERIFY_END)
        following = {}
        for tails, ways in batch.items():
            poll(VERIFY_END)
            length = bin(tails).count("1")
            # Both length and k-length are nondecreasing under extension.
            if length - 1 > excess or k - length > deficit:
                continue
            if k >= first:
                hist[k][length] += ways
            if k == last:
                continue

            # Set bits in increasing order are the minimum final ranks of
            # increasing subsequences of lengths 1,2,... in the permutation.
            # Append rank r and raise all old ranks >= r by one. The new
            # entry extends exactly the lengths whose minimum tail was < r;
            # it replaces the first remaining tail, or creates a new length.
            # Deleting the last entry and standardising uniquely reverses
            # each extension, so multiplicities count actual permutations.
            for pos in range(k + 1):  # Appended rank is pos+1.
                if (pos & 15) == 0:
                    poll(VERIFY_END)
                bit = 1 << pos
                low = tails & (bit - 1)
                high = tails ^ low
                new = low | bit | ((high & (high - 1)) << 1)
                following[new] = following.get(new, 0) + ways
                if len(following) == batch_cap:
                    # Counts are additive across batches; no full state
                    # catalogue is needed even when many masks are reachable.
                    extend(k + 1, following)
                    following.clear()
        if following:
            extend(k + 1, following)

    extend(1, {1: 1})  # The single permutation (1).

    def band(h, k):
        width = 1 << h
        return max(width, k * width - deficit), min(k * width, width + excess)

    @lru_cache(maxsize=16384)
    def coefficient(h, k, e):
        poll(VERIFY_END)
        if k < h + 1:
            raise ArithmeticError("invalid verification stencil")
        lo, hi = band(h, k)
        if not lo <= e <= hi:
            return 0
        if h == 0:
            return hist[k][e]

        def product_at(a, b):
            al, ah = band(h - 1, a)
            bl, bh = band(h - 1, b)
            total = 0
            for u in range(max(al, e - bh), min(ah, e - bl) + 1):
                if (u & 31) == 0:
                    poll(VERIFY_END)
                total += coefficient(h - 1, a, u) * coefficient(h - 1, b, e - u)
            return total

        return product_at(k - 1, k + 1) - product_at(k, k)

    try:
        return coefficient(t, n, j)
    finally:
        coefficient.cache_clear()


def run():
    # done[t] starts one before the first legal centre, not at a padded term.
    done = list(range(MAX_DEPTH + 1))
    rows = [[None] * (MAX_SIZE + 1) for _ in range(MAX_DEPTH)]
    partial = None
    verifying = False
    witness = None
    status = "none_found"
    note = "No negative coefficient occurred in the completed search."

    try:
        fact = [factorial(i) for i in range(MAX_SIZE + 1)]
        # Partition counts are scheduling costs only, not LIS counts.
        parts = [1] + [0] * MAX_SIZE
        for a in range(1, MAX_SIZE + 1):
            poll()
            for b in range(a, MAX_SIZE + 1):
                poll()
                parts[b] += parts[b - a]

        while True:
            poll()
            ready = []
            m = done[0] + 1
            if m <= MAX_SIZE:
                ready.append((m * parts[m], 0, m))
            for t in range(1, MAX_DEPTH + 1):
                poll()
                n = done[t] + 1
                if done[t - 1] >= n + 1:
                    # Prefer cheap ready cases, estimating convolution work
                    # from operand lengths and integer widths, not just depth.
                    scale = 1 << (t - 1)
                    length = (n + 1) * scale + 1
                    words = 1 + scale * (1 + fact[n + t].bit_length()) // 64
                    cost = length * length * (1 + words * words // 32)
                    ready.append((cost, t, n))
            if not ready:
                break
            _, t, n = min(ready)
            if t == 0:
                poly = base_polynomial(n, fact)
            else:
                prev = rows[t - 1]
                poly = transform(prev[n - 1], prev[n], prev[n + 1])
                for j, c in enumerate(poly):
                    if (j & 63) == 0:
                        poll()
                    partial = (t, n, j)
                    if c < 0:
                        verifying = True
                        if verify(t, n, j) != c:
                            raise ArithmeticError("independent coefficient disagreed")
                        witness = {"t": t, "n": n, "j": j, "c": c}
                        status = "counterexample"
                        note = "Independent permutation counting confirmed the negative coefficient."
                        break
                if witness is not None:
                    break
                partial = None
            if t < MAX_DEPTH:
                rows[t][n] = poly
            done[t] = n

    except Cutoff:
        if verifying:
            status = "error"
            note = "The candidate could not be independently verified before the time cutoff."
        else:
            note = "The search reached its time cutoff without finding a negative coefficient."
    except (ArithmeticError, RuntimeError, ValueError, MemoryError) as exc:
        status = "error"
        note = "Exact computation failed: " + (str(exc) or type(exc).__name__) + "."

    ranges = []
    for t in range(1, MAX_DEPTH + 1):
        centres = f"{t + 1}..{done[t]}" if done[t] > t else "none"
        ranges.append(f"t={t}: n={centres}")
    checked = "Full coefficient scans (inclusive): " + "; ".join(ranges)
    if partial is not None:
        t, n, j = partial
        checked += f"; additionally t={t}, n={n}, j=0..{j} inclusive"
    print(json.dumps({"status": status, "checked": checked, "witness": witness, "note": note}))


if __name__ == "__main__":
    run()
```
