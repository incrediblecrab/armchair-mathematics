```python
from time import monotonic

START = monotonic()

import json
from fractions import Fraction
from functools import lru_cache
from math import gcd


FIRST, LAST = 901, 1200
CAP = 4096
deadline = START + 845  # Reserve time for independent verification.


class TimeUp(Exception):
    pass


def tick():
    if monotonic() >= deadline:
        raise TimeUp


# Strict reading: S may contain any positive integers, but only S intersected
# with [1,n] matters. Every subset of [4,n] is a possible set of allowed
# lengths, including the empty set and the full set. G uses exactly one extra
# forbidden length, even when forbidding it changes no permutations.
def tables():
    f = [1] * (LAST + 1)
    a = [0] * (LAST + 1)
    a[0] = 1
    for t in range(1, LAST + 1):
        tick()
        f[t] = t * f[t - 1]
        # Base EGF F = exp(-x-x^2/2-x^3/3)/(1-x) satisfies (1-x)F'=x^3 F.
        h = t - 1
        a[t] = h * a[t - 1]
        if t >= 4:
            a[t] += h * (h - 1) * (h - 2) * a[t - 4]
    return f, a


def single_gcd(n, f, a):
    # k=n-1 gives a[n]; k=n gives a[n]-(n-1)!.
    g = gcd(a[n], f[n - 1])
    for k in range(4, n - 1):
        tick()
        marked = 0
        d = 1
        for j in range(1, n // k + 1):
            tick()
            d *= k * j
            r = n - j * k
            if a[r]:
                # Choose an unordered set of j disjoint marked k-cycles.
                term = (f[n] // (d * f[r])) * a[r]
                marked += term if j % 2 else -term
        g = gcd(g, marked)
        if g == 1:
            break
    return g


def factors(g, n):
    # Trial divisors suffice because G divides (n-1)!.
    for p in range(2, n):
        tick()
        if g == 1:
            return
        if g % p:
            continue
        e, q = 0, 1
        while g % p == 0:
            tick()
            g //= p
            e += 1
            q *= p
        yield p, e, q
    if g != 1:
        raise ArithmeticError("unaccounted prime factor of G")


def automatically_divides(n, p, q):
    # If q=p^e divides n-r, 1<=r<=3<p, some m*b_m is prime to p
    # because their sum is n. Removing one such cycle gives
    # C*m*b_m = (n)_m*C_remaining. Since m>=4, (n)_m contains n-r.
    # Thus EVERY cycle-type count is divisible by q.
    return p >= 5 and any((n - r) % q == 0 for r in (1, 2, 3))


def factorial_valuation(n, p):
    v = 0
    while n:
        tick()
        n //= p
        v += n
    return v


@lru_cache(maxsize=2)
def profile(p):
    v = [factorial_valuation(i, p) for i in range(LAST + 1)]
    # best[m][s]: maximum valuation of prod(l^b_l b_l!) for total s
    # using lengths >=m, or -1 if impossible. Polynomial-size knapsack.
    best = [None] * (LAST + 2)
    best[LAST + 1] = [0] + [-1] * LAST
    for m in range(LAST, 3, -1):
        tick()
        old = best[m + 1]
        row = old.copy()
        vm = v[m] - v[m - 1]
        for b in range(1, LAST // m + 1):
            tick()
            used = b * m
            w = b * vm + v[b]
            row[used] = max(row[used], w)
            for s in range(m + 1, LAST - used + 1):
                tick()
                if old[s] >= 0 and old[s] + w > row[used + s]:
                    row[used + s] = old[s] + w
        best[m] = row
    return v, best


def obstruction(n, p, e, q, f):
    v, best = profile(p)
    target = v[n] - e + 1
    if best[4][n] < target:
        return None

    def types(rem, first, need, mask, den):
        tick()
        if rem == 0:
            yield mask, den
            return
        for m in range(first, rem + 1):
            tick()
            if best[m][rem] < max(0, need):
                break
            vm = v[m] - v[m - 1]
            for b in range(1, rem // m + 1):
                tick()
                left = rem - m * b
                missing = need - b * vm - v[b]
                if best[m + 1][left] >= max(0, missing):
                    yield from types(left, m + 1, missing, mask | (1 << m),
                                     den * m**b * f[b])

    # The coefficient for mask M is the sum of C over types of EXACT
    # support M. The count with allowed set B sums coefficients for M subset B.
    # The least integer mask with nonzero coefficient therefore gives an
    # actual failing allowed set, since all its proper submasks are smaller.
    # If a bin overflows, rescan smaller disjoint intervals, lowest first.
    bins = [(0, 1 << (n + 1))]
    while bins:
        tick()
        lo, hi = bins.pop()
        sums = {}
        overflow = False
        smallest, largest = hi, lo - 1
        for mask, den in types(n, 4, target, 0, 1):
            tick()
            if not lo <= mask < hi:
                continue
            smallest = min(smallest, mask)
            largest = max(largest, mask)
            if not overflow:
                if len(sums) == CAP and mask not in sums:
                    overflow = True
                else:
                    sums[mask] = (sums.get(mask, 0) + f[n] // den) % q
        if overflow:
            mid = (smallest + largest + 1) // 2
            bins.append((mid, largest + 1))
            bins.append((smallest, mid))
        else:
            answer = hi
            for mask, residue in sums.items():
                tick()
                if residue and mask < answer:
                    answer = mask
            if answer < hi:
                return answer
    return None


def failing_allowed_set(n, g, f):
    # g_3 divides G_3 because the singleton exclusions are among all S.
    # Equality requires divisibility by EVERY full prime power in G_3.
    for p, e, q in factors(g, n):
        tick()
        if not automatically_divides(n, p, q):
            mask = obstruction(n, p, e, q, f)
            if mask is not None:
                return mask
    return None


# Independent verification uses the cycle containing a distinguished point:
# d[t] = sum over allowed m of (t-1)!/(t-m)! * d[t-m].
def verify_single_gcd(n, f):
    g = 0
    for k in range(4, n + 1):
        tick()
        d = [1] + [0] * n
        h = 0
        for t in range(4, n + 1):
            tick()
            # h is the recurrence sum before dropping the m=k term.
            # Shifting all previous terms up one length leaves only m=4 new.
            h = (t - 1) * h + (t - 1) * (t - 2) * (t - 3) * d[t - 4]
            d[t] = h
            if t >= k and d[t - k]:
                d[t] -= (f[t - 1] // f[t - k]) * d[t - k]
        g = gcd(g, d[n])
    return g


def direct_residue(n, mask, q, f):
    sizes = []
    for m in range(4, n + 1):
        tick()
        if mask & (1 << m):
            sizes.append(m)
    d = [1] + [0] * n
    for t in range(4, n + 1):
        tick()
        value = 0
        for m in sizes:
            tick()
            if m > t:
                break
            if d[t - m]:
                value += (f[t - 1] // f[t - m]) * d[t - m]
        d[t] = value % q
    return d[n]


def verify_all_sets(n, p, e, q, f):
    # Independently cover potential failures, without using the search DP.
    # An inclusion-minimal failing allowed set B has a nonzero exact-support
    # coefficient (subset inversion), so some type on B has q not dividing C.
    # Check the defining recurrence on every such candidate B.
    v = [factorial_valuation(i, p) for i in range(n + 1)]
    rates = []
    for m in range(4, n + 1):
        tick()
        vm = v[m] - v[m - 1]
        u = (p - 1) * vm + 1
        rates.append((Fraction(u, m), m, u, vm))
    rates.sort(reverse=True)

    @lru_cache(maxsize=CAP)
    def divisible(mask):
        return direct_residue(n, mask, q, f) == 0

    def walk(i, rem, need, mask):
        tick()
        if not rem:
            return need > 0 or divisible(mask)
        for j in range(i, len(rates)):
            tick()
            _, m, u, vm = rates[j]
            # (p-1)*v_p(m^b b!) <= b*u. All subsequent rates are <= u/m.
            if rem * u < (p - 1) * need * m:
                break
            for b in range(1, rem // m + 1):
                tick()
                if not walk(j + 1, rem - b * m, need - b * vm - v[b],
                            mask | (1 << m)):
                    return False
        return True

    return walk(0, n, v[n] - e + 1, 0)


def verify(n, g, mask, f):
    if n < 5 or verify_single_gcd(n, f) != g:
        raise ArithmeticError("independent singleton gcd check failed")
    predicted = n >= 111 and n % 81 == 30
    if mask is not None:
        residue = direct_residue(n, mask, g, f)
        if predicted or not residue:
            raise ArithmeticError("independent inequality check failed")
        forbidden = []
        for m in range(1, n + 1):
            tick()
            if not mask & (1 << m):
                forbidden.append(m)
        return {"n": n, "S": forbidden, "G_3": str(g),
                "a_S_mod_G_3": str(residue)}
    if not predicted:
        raise ArithmeticError("equality does not refute this case")
    for p, e, q in factors(g, n):
        tick()
        if not automatically_divides(n, p, q) and not verify_all_sets(n, p, e, q, f):
            raise ArithmeticError("independent universal divisibility check failed")
    return {"n": n, "g_3": str(g), "G_3": str(g)}


def main():
    global deadline
    last = FIRST - 1
    candidate = None

    def result(status, witness, note):
        checked = (f"All integers {FIRST} <= n <= {last}, in increasing order"
                   if last >= FIRST else f"No completed cases starting at n={FIRST}")
        return {"status": status, "checked": checked, "witness": witness, "note": note}

    try:
        f, a = tables()
        for n in range(FIRST, LAST + 1):
            tick()
            g = single_gcd(n, f, a)
            mask = failing_allowed_set(n, g, f)
            if (mask is not None) != (n >= 111 and n % 81 == 30):
                candidate = n
                deadline = START + 895
                witness = verify(n, g, mask, f)
                last = n
                return result("counterexample", witness,
                              "Independent verification contradicts the proposed equivalence.")
            last = n
        return result("none_found", None, "The equivalence held throughout the checked range.")
    except TimeUp:
        if candidate is not None:
            return result("error", None, f"Independent verification timed out at n={candidate}.")
        return result("none_found", None, "The time budget expired before the next case was decided.")
    except (ArithmeticError, ValueError, MemoryError, RecursionError) as exc:
        return result("error", None, f"Computation stopped with {type(exc).__name__}: {exc}.")


if __name__ == "__main__":
    print(json.dumps(main(), separators=(",", ":")))
```
