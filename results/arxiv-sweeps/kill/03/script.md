```python
#!/usr/bin/env python3
"""
Optional arguments: p15 p22, as integer masks (bit j is the coefficient of x^j).
The excerpt does not specify the paper's masks. With no arguments, search
x^k+x+1 and its reciprocal at each degree; supplying masks fixes both choices.
"""
import time

START = time.monotonic()
SEARCH_END = START + 865
VERIFY_END = START + 892

import json
import sys
from fractions import Fraction

BLOCK = 8192


class Deadline(Exception):
    pass


def check_time(end):
    if time.monotonic() >= end:
        raise Deadline


def cases():
    ks = (15, 22)
    args = sys.argv[1:]
    if len(args) == 2:
        masks = {k: (int(s, 0),) for k, s in zip(ks, args)}
    elif not args:
        masks = {
            k: ((1 << k) | 3, (1 << k) | (1 << (k - 1)) | 1)
            for k in ks
        }
    else:
        raise ValueError("expected either no arguments or two polynomial masks")

    for k in ks:
        for p in masks[k]:
            if p >> k != 1 or not (p & 1):
                raise ValueError(f"{p:#x} is not a degree-{k} mask with constant term 1")

    # Nearest integers to 0.65 M and 0.45 M, respectively.
    for k, numerator in ((15, 13), (22, 9)):
        r = (numerator * ((1 << k) - 1) + 10) // 20
        for p in masks[k]:
            yield k, p, r

    # Cover both rounding conventions at every interior twentieth.
    for k in ks:
        m = (1 << k) - 1
        for j in range(1, 20):
            for r in sorted({j * m // 20, (j * m + 19) // 20}):
                for p in masks[k]:
                    yield k, p, r

    for r in range(1, ((1 << 15) - 1) // 2 + 1):
        for p in masks[15]:
            yield 15, p, r

    # Spend remaining time refining the degree-22 grid. The shorter half
    # suffices: the complementary window has the negated deviation vector.
    m = (1 << 22) - 1
    den = 40
    while den < 2 * m:
        for j in range(1, den // 2, 2):
            r = (j * m + den // 2) // den
            if 1 <= r <= m // 2:
                for p in masks[22]:
                    yield 22, p, r
        den *= 2


def degree_period(k, p):
    top = 1 << k
    m = top - 1
    g = bytearray(m)
    x = 1
    for start in range(0, m, BLOCK):
        check_time(SEARCH_END)
        for i in range(start, min(start + BLOCK, m)):
            if x == 1 and i:
                raise ValueError(f"{p:#x} has period {i}, not {m}")
            g[i] = x.bit_length() - 1
            x <<= 1
            if x & top:
                x ^= p
    if x != 1:
        raise ValueError(f"{p:#x} did not return to 1 after {m} steps")
    return g + g


def scan(k, p, g, r, log):
    m = (1 << k) - 1
    limit_sq = 4 * m * m * (1 << k)
    z = [m * g.count(bytes((j,)), 0, r) - (r << j) for j in range(k)]
    score = low = high = sum(map(abs, z))
    t_low = t_high = 0
    log[r] = 1

    for start in range(1, m, BLOCK):
        check_time(SEARCH_END)
        stop = min(start + BLOCK, m)
        outgoing = g[start - 1:stop - 1]
        incoming = g[start + r - 1:stop + r - 1]
        for t, (a, b) in enumerate(zip(outgoing, incoming), start):
            if a == b:
                continue
            old_a, old_b = z[a], z[b]
            new_a, new_b = old_a - m, old_b + m
            z[a], z[b] = new_a, new_b
            score += abs(new_a) - abs(old_a) + abs(new_b) - abs(old_b)
            if score < low:
                low, t_low = score, t
            elif score > high:
                high, t_high = score, t
        log[r] = stop
        if (high - low) ** 2 > limit_sq:
            return k, p, r, t_high, t_low, high, low
    return None


def search(ledger):
    periods = {}
    for k, p, r in cases():
        check_time(SEARCH_END)
        key = (k, p)
        log = ledger.setdefault(key, {})
        if r in log:
            continue
        if key not in periods:
            periods[key] = degree_period(k, p)
        hit = scan(k, p, periods[key], r, log)
        if hit is not None:
            return hit
    return None


# Independent verifier: polynomial long division, carryless multiplication,
# and direct rational evaluation of D; no period table or rolling scores.
def remainder(a, p):
    bits = p.bit_length()
    while a.bit_length() >= bits:
        a ^= p << (a.bit_length() - bits)
    return a


def multiply(a, b, p):
    product = 0
    while b:
        if b & 1:
            product ^= a
        a <<= 1
        b >>= 1
    return remainder(product, p)


def x_power(n, p):
    value, base = 1, 2
    while n:
        if n & 1:
            value = multiply(value, base, p)
        base = multiply(base, base, p)
        n >>= 1
    return value


def prime_factors(n):
    q = 2
    while q * q <= n:
        if n % q == 0:
            yield q
            while n % q == 0:
                n //= q
        q += 1
    if n > 1:
        yield n


def direct_D(k, p, r, t):
    m = (1 << k) - 1
    counts = [0] * k
    value = x_power(t, p)
    for start in range(0, r, BLOCK):
        check_time(VERIFY_END)
        for _ in range(min(BLOCK, r - start)):
            counts[value.bit_length() - 1] += 1
            value = remainder(value << 1, p)
    return sum(abs(c - Fraction(r << j, m)) for j, c in enumerate(counts)) / 2


def verify(hit):
    k, p, r, t, u, st, su = hit
    m = (1 << k) - 1
    if not (p >> k == 1 and p & 1 and 1 <= r <= m and 0 <= t < m and 0 <= u < m):
        raise ArithmeticError("invalid candidate parameters")
    # Order m makes all m nonzero residues powers of x, hence units.
    if x_power(m, p) != 1 or any(x_power(m // q, p) == 1 for q in prime_factors(m)):
        raise ArithmeticError("independent primitive-polynomial check failed")
    dt, du = direct_D(k, p, r, t), direct_D(k, p, r, u)
    if 2 * m * dt != st or 2 * m * du != su or (dt - du) ** 2 <= (1 << k):
        raise ArithmeticError("independent discrepancy check failed")
    return {"p": p, "k": k, "r": r, "t": t, "u": u, "S_t": st, "S_u": su}


def ranges(values):
    runs = []
    for v in sorted(values):
        if runs and runs[-1][1] == v - 1:
            runs[-1][1] = v
        else:
            runs.append([v, v])
    return ",".join(str(a) if a == b else f"{a}..{b}" for a, b in runs)


def coverage(ledger):
    parts = []
    for (k, p), log in sorted(ledger.items()):
        m = (1 << k) - 1
        tag = f"k={k},p={p:#x}"
        full = ranges(r for r, n in log.items() if n == m)
        if full:
            parts.append(f"{tag}: r={full}, offsets 0..{m - 1}")
        for r, n in log.items():
            if n < m:
                parts.append(f"{tag}: r={r}, offsets 0..{n - 1}")
    return ("Inclusive ranges; " + "; ".join(parts)) if parts else "No windows evaluated"


def main():
    ledger = {}
    hit = witness = None
    status = "none_found"
    note = "No violating pair occurred in the stated ranges."
    try:
        hit = search(ledger)
        if hit is not None:
            witness = verify(hit)
            status = "counterexample"
            note = "Direct rational recounts of the two windows verify the strict violation for the displayed primitive polynomial."
    except Deadline:
        if hit is None:
            note = "The search reached its wall-time cutoff without finding a violating pair in the stated ranges."
        else:
            status = "error"
            note = "The candidate could not be independently verified before the verification cutoff."
    except Exception as exc:
        status = "error"
        note = f"{type(exc).__name__}: {exc}."
    print(json.dumps({"status": status, "checked": coverage(ledger),
                      "witness": witness, "note": note}, separators=(",", ":")))


if __name__ == "__main__":
    main()
```
