```python
import time

START = time.monotonic()
SEARCH_END = START + 850
VERIFY_END = START + 890

import json
from math import comb, gcd, isqrt

LO, HI = 8193, 16384


class SearchTimeout(Exception):
    pass


def poll():
    if time.monotonic() >= SEARCH_END:
        raise SearchTimeout


def audit_poll():
    if time.monotonic() >= VERIFY_END:
        raise RuntimeError("The reserved witness verification time expired")


class Coverage:
    def __init__(self):
        self.prime_to = self.mirror_to = LO - 1
        self.radius = -1
        self.band = None
        self.band_to = LO - 1
        self.task = ""
        self.steps = 0

    def begin(self, task):
        self.task = task
        self.steps = 0

    def describe(self):
        parts = [
            f"Target: {LO}..{HI} inclusive minus both displayed families; "
            "nonconstant bits normalized to b[0]=0 by complement"
        ]
        if self.prime_to >= LO:
            parts.append(
                f"all words ruled out through n={self.prime_to} whenever "
                "one of n-1,n,n+1 is prime"
            )
        if self.mirror_to >= LO:
            parts.append(
                f"on remaining odd n through {self.mirror_to}, all palindromes "
                "whose left-half ones, up to complement, form a single interval "
                "or occupy at most two positions"
            )
        if self.radius >= 0 or self.band is not None:
            parts.append("radius of position k = n//2-min(k,n-k)")
        if self.radius >= 0:
            parts.append(
                f"on all remaining n, all words supported at radii <= {self.radius}"
            )
        if self.band is not None and self.band_to >= LO:
            parts.append(
                f"on remaining n through {self.band_to}, also all words with "
                f"outermost occupied radius {self.radius + 1}..{self.band}"
            )
        if self.task:
            parts.append(f"{self.task}: {self.steps} trials")
        return "; ".join(parts)


def eligible_sizes(log):
    excluded = set()
    t = 2
    while 4 * t * t - 1 <= HI:
        poll()
        excluded.add(4 * t * t - 1)
        t += 1

    # Strict reading: the congruence restriction is on i, not the Fibonacci
    # index j=2i+2. The entire size is excluded, not just its known functions.
    j, a, b = 0, 0, 1
    while a * b + 1 <= HI:
        poll()
        if j >= 6 and j % 2 == 0 and ((j - 2) // 2) % 3 != 1:
            excluded.add(a * b + 1)
        j, a, b = j + 1, b, a + b

    primes = bytearray(b"\x01") * (HI + 2)
    primes[:2] = b"\x00\x00"
    for p in range(2, isqrt(HI + 1) + 1):
        poll()
        if primes[p]:
            primes[p * p::p] = bytes((HI + 1 - p * p) // p + 1)

    live = bytearray(HI + 1)
    for n in range(LO, HI + 1):
        poll()
        # If n-3 < p-1 <= n, every (p-1)st forward difference must
        # vanish. Its coefficients are all 1 mod p, so every window of
        # p bits is constant. Overlapping windows force the whole word.
        if n not in excluded and not (primes[n - 1] or primes[n] or primes[n + 1]):
            live[n] = 1
        log.prime_to = n
    return live


def mirror_search(n, interval, log):
    # For odd n and a palindrome, the even centered moments vanish.
    # The remaining equation on the left half has signed weights
    # (-1)^k g_n(k), where g_m(k)=(m-2k) C(m,k).
    # Its prefix sum through k is n/(n-1) * (-1)^k g_{n-1}(k).
    # Thus two singleton layers need an opposite-parity collision of g_n;
    # an interval needs a same-parity collision of g_{n-1}. The zero
    # prefix sums at -1 and n//2 give only the constant full interval.
    m = n - int(interval)
    last = (m - 1) // 2
    # The sign of g(k+1)-g(k) is the sign of (m-2k-1)^2-(m+1).
    # Split at the first maximum, including a possible plateau collision.
    a = (m - isqrt(m + 1)) // 2
    b = a + 1
    ca = comb(m, a)
    cb = ca * (m - a) // b
    while a >= 0 and b <= last:
        poll()
        log.steps += 1
        x, y = (m - 2 * a) * ca, (m - 2 * b) * cb
        if x == y and ((a ^ b) & 1) == (0 if interval else 1):
            bits = bytearray(n + 1)
            for k in (range(a + 1, b + 1) if interval else (a, b)):
                audit_poll()
                bits[k] = bits[n - k] = 1
            if bits[0]:
                bits = bits.translate(bytes.maketrans(b"\x00\x01", b"\x01\x00"))
            return bits
        if x >= y:
            ca = ca * a // (m - a + 1)
            a -= 1
        if y >= x:
            cb = cb * (m - b) // (b + 1)
            b += 1
    return None


def scaled_rows(n, radius):
    # G_i = gcd(C(n,i), ..., C(n,n//2)). Store C(n,i)/G_i with
    # its sign, and D_i=G_{i+1}/G_i. No large table is shared across n.
    rows = []
    u = 1
    for r in range(radius + 1):
        poll()
        i = n // 2 - r
        div = 1
        if r:
            # Reduce C(n,i)/G_{i+1} to lowest terms u/div.
            a, b = u * (i + 1), n - i
            g = gcd(a, b)
            u, div = a // g, b // g
        v = -u if i & 1 else u
        d = n - 2 * i
        rows.append((v, v * d, v * d * d, div))
    return rows


def shell_search(n, outer, rows, path, log):
    # No symmetry restriction here. Enumerate the two independent bits
    # at each shell, requiring a one on the outermost occupied shell.
    # Stack space is linear in depth, regardless of the number of trials.
    h = n // 2
    sign = -1 if n & 1 else 1
    stack = [(outer, 0, 0, 0, 1)]
    while stack:
        poll()
        r, s0, s1, s2, mask = stack.pop()
        log.steps += 1
        if mask < 3:
            stack.append((r, s0, s1, s2, mask + 1))
        i = h - r
        left, right = mask & 1, mask >> 1
        if (i == 0 and left) or (2 * i == n and right):
            continue

        # Partial moments use the basis 1, n-2k, (n-2k)^2, scaled by G_i.
        v0, v1, v2, div = rows[r]
        plus, minus = left + sign * right, left - sign * right
        a, b, c = s0 + plus * v0, s1 + minus * v1, s2 + plus * v2
        path[r] = mask
        if r:
            # Every possible inner contribution is divisible by G_{i+1}.
            if div == 1:
                stack.append((r - 1, a, b, c, 0))
            elif a % div == b % div == c % div == 0:
                stack.append((r - 1, a // div, b // div, c // div, 0))
        elif a == b == c == 0:
            bits = bytearray(n + 1)
            for j in range(outer + 1):
                audit_poll()
                k = h - j
                if path[j] & 1:
                    bits[k] = 1
                if path[j] & 2:
                    bits[n - k] = 1
            return bits
    return None


def search(log):
    live = eligible_sizes(log)
    for n in range(LO, HI + 1):
        poll()
        if live[n] and n & 1:
            for interval in (False, True):
                poll()
                label = "interval merge after completed singleton merge" if interval else "singleton merge"
                log.begin(f"n={n}, {label}")
                bits = mirror_search(n, interval, log)
                if bits is not None:
                    return n, bits
        log.mirror_to = n
        log.task = ""

    # At full radius these shells partition ALL normalized nonconstant
    # words. Widen across sizes in bands so one expensive size does not
    # monopolize the budget before other sizes get their cheaper tests.
    first, last = 0, 3
    while first <= HI // 2:
        poll()
        last = min(last, HI // 2)
        log.band, log.band_to = last, LO - 1
        for n in range(LO, HI + 1):
            poll()
            top = min(last, n // 2)
            if live[n] and first <= top:
                rows = scaled_rows(n, top)
                path = bytearray(top + 1)
                for r in range(first, top + 1):
                    log.begin(f"n={n}, smaller radii complete, radius {r} DFS mask")
                    poll()
                    bits = shell_search(n, r, rows, path, log)
                    if bits is not None:
                        return n, bits
            log.band_to = n
            log.task = ""
        log.radius, log.band = last, None
        first, last = last + 1, 2 * last + 1
    return None


def verify(n, bits):
    audit_poll()
    if not LO <= n <= HI or n < 1 or len(bits) != n + 1:
        raise ValueError("Invalid witness domain")
    root = isqrt(n + 1)
    if root >= 4 and root % 2 == 0 and root * root == n + 1:
        raise ValueError("Witness belongs to the square family")
    i, a, b = 2, 8, 13
    while a * b + 1 <= n:
        audit_poll()
        if i % 3 != 1 and a * b + 1 == n:
            raise ValueError("Witness belongs to the Fibonacci family")
        i, a, b = i + 1, a + b, a + 2 * b

    # Recompute the three uncentered sums from the explicit bits.
    # Vanishing is equivalent to degree <= n-3: successively apply
    # the nth difference to q, x*q, x^2*q. No fourth sum is required.
    ones = []
    s0 = s1 = s2 = 0
    choose = 1
    for k, bit in enumerate(bits):
        audit_poll()
        if bit not in (0, 1):
            raise ValueError("Non-Boolean witness")
        if bit:
            ones.append(k)
            w = -choose if k & 1 else choose
            s0 += w
            s1 += k * w
            s2 += k * k * w
        choose = choose * (n - k) // (k + 1)
    if bits[0] or not ones or (s0, s1, s2) != (0, 0, 0):
        raise ValueError("Normalization, nonconstancy, or moment verification failed")

    # Direct definition check, independent of the moment criterion:
    # interpolate on 0..d by Lagrange and predict all three unused bits.
    # At integer x>d the basis values are integers; stream them backwards.
    d = n - 3
    for x in range(d + 1, n + 1):
        audit_poll()
        basis = comb(x, d)
        value = 0
        for k in range(d, -1, -1):
            audit_poll()
            if bits[k]:
                value += basis
            if k:
                basis, rem = divmod(
                    -basis * k * (x - k), (d - k + 1) * (x - k + 1)
                )
                if rem:
                    raise ArithmeticError("Nonintegral Lagrange basis value")
        if value != bits[x]:
            raise ValueError("Direct interpolation did not reproduce the witness")
    return {"n": n, "ones": ones}  # Every unlisted position is zero.


def main():
    log = Coverage()
    status, witness = "none_found", None
    try:
        candidate = search(log)
        if candidate is None:
            note = "No counterexample exists in the completed finite range."
        else:
            witness = verify(*candidate)
            status = "counterexample"
            note = "The listed one-positions define a nonconstant Boolean word verified by exact moments and direct interpolation."
    except SearchTimeout:
        note = "The search budget expired without a counterexample in the reported coverage."
    except Exception as exc:
        status, witness = "error", None
        note = f"{type(exc).__name__}: {str(exc).rstrip('.')}."
    print(json.dumps({"status": status, "checked": log.describe(),
                      "witness": witness, "note": note}, separators=(",", ":")))


if __name__ == "__main__":
    main()
```
