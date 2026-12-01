```python
import time

DEADLINE = time.monotonic() + 875

import json
from math import gcd, isqrt


LOW = 10**10
HIGH = LOW + 1_000
MOD = 720
PRIORITY = 274647 % MOD
SET_CAP = 1_400_000
ROOT_LIMIT = 64


class TimeUp(Exception):
    pass


def tick():
    if time.monotonic() >= DEADLINE:
        raise TimeUp


def make_tables():
    # B contains exactly the values t²(1+u²) <= HIGH, including t=0.
    # For S=isqrt(HIGH), there are at most 1+S+sum(S//t, t=1..S)
    # insertions, below SET_CAP here. Never truncate a decision table.
    B = {0}
    for t in range(1, isqrt(HIGH) + 1):
        tick()
        tt = t * t
        umax = isqrt(HIGH // tt - 1)
        if len(B) + umax + 1 > SET_CAP:
            raise RuntimeError("The normalized value table would exceed its cap")
        for u in range(umax + 1):
            tick()
            B.add(tt * (1 + u * u))

    roots = {}
    for q in range(2, ROOT_LIMIT + 1):
        tick()
        qq = q * q
        table = {}
        for r in range(qq):
            tick()
            table.setdefault(r * r % qq, []).append(r)
        roots[q] = table
    return B, roots


def fits_pair(n, x, y, B, roots):
    # For positive x,y, divide by gcd(x,y)² to obtain
    # d = p² z² + q² b, with gcd(p,q)=1 and b in B.
    g = gcd(x, y)
    gg = g * g
    if n % gg:
        return False
    p, q = x // g, y // g
    pp, qq = p * p, q * q
    d = (n - x * x * (1 + y * y)) // gg
    zmax, bmax = isqrt(d) // p, d // qq

    residues, step = (0,), 1
    if 2 <= q <= ROOT_LIMIT:
        step = qq
        residues = roots[q].get(d * pow(pp, -1, qq) % qq, ())
        if not residues:
            return False

    # Compare upper bounds on the two scan lengths. Either scan is complete.
    if bmax // pp + 1 < len(residues) * (zmax // step + 1):
        first = d * pow(qq, -1, pp) % pp if pp != 1 else 0
        for b in range(first, bmax + 1, pp):
            tick()
            if b in B:
                zz = (d - qq * b) // pp  # Exact by the choice of first.
                if isqrt(zz) ** 2 == zz:
                    return True
    else:
        for first in residues:
            tick()
            for z in range(first, zmax + 1, step):
                tick()
                gap = d - pp * z * z
                if (step == qq or gap % qq == 0) and gap // qq in B:
                    return True
    return False


def represented(n, B, roots):
    # Strict reading: n>0 and all five integers are independent, with zeros
    # allowed. Signs disappear under squaring; there is no residue hypothesis.
    # y=0 gives x²(1+z²); x=0 gives (yt)²(1+u²). Their union is exactly B
    # within the search bound, since any nonnegative |yt| is possible.
    if n in B:
        return True
    s = isqrt(n)
    # Try the small parameter box first, then its disjoint complement.
    for ya, yb, xa, xb in ((1, 8, 1, 8), (1, 8, 9, s), (9, s, 1, s)):
        tick()
        for y in range(ya, min(yb, s) + 1):
            tick()
            xmax = min(xb, isqrt(n // (1 + y * y)))
            for x in range(xa, xmax + 1):
                tick()
                if fits_pair(n, x, y, B, roots):
                    return True
    return False


def directly_represented(n):
    # Independent verifier: enumerate the actual two right-hand terms at
    # each y, without the normalized table, gcd reduction, or residue sieve.
    # y>sqrt(n) forces x=t=0, impossible for positive n.
    s = isqrt(n)
    for y in range(s + 1):
        tick()
        right = {0}  # t=0, or arbitrary t,u when y=0.
        tmax = s // y if y else 0
        for t in range(1, tmax + 1):
            tick()
            yt = y * t
            umax = isqrt(n - yt * yt) // yt
            if len(right) + umax + 1 > SET_CAP:
                raise RuntimeError("The direct verification table would exceed its cap")
            for u in range(umax + 1):
                tick()
                right.add(yt * yt + (yt * u) ** 2)

        if n in right:  # x=0; z is immaterial.
            return True
        for x in range(1, isqrt(n // (1 + y * y)) + 1):
            tick()
            xx = x * x
            h = n - xx - (x * y) ** 2
            zmax = isqrt(h) // x
            if zmax + 1 <= len(right):
                for z in range(zmax + 1):
                    tick()
                    if h - (x * z) ** 2 in right:
                        return True
            else:
                for value in right:
                    tick()
                    rem = h - value
                    if rem >= 0 and rem % xx == 0:
                        z = isqrt(rem // xx)
                        if (x * z) ** 2 + value == h:
                            return True
    return False


def run():
    last = [None, None]
    verifying = None

    def result(status, note, witness=None):
        parts = [
            f"({LOW} < n <= {end} and n % {MOD} {op} {PRIORITY})"
            for end, op in zip(last, ("==", "!="))
            if end is not None
        ]
        return {
            "status": status,
            "checked": " or ".join(parts) or "empty (no completed cases)",
            "witness": witness,
            "note": note,
        }

    try:
        B, roots = make_tables()
        for tier in (0, 1):
            tick()
            for n in range(LOW + 1, HIGH + 1):
                tick()
                if (n % MOD == PRIORITY) != (tier == 0):
                    continue
                if not represented(n, B, roots):
                    verifying = n
                    del B
                    if directly_represented(n):
                        raise RuntimeError(f"The two searches disagreed at n={n}")
                    last[tier] = n
                    return result(
                        "counterexample",
                        "Independent exhaustive enumeration confirmed that the witness has no representation.",
                        {"n": n},
                    )
                last[tier] = n
        return result("none_found", "Every integer in the requested interval had a representation.")
    except TimeUp:
        if verifying is not None:
            return result("none_found", f"Verification timed out at n={verifying}, which is not counted.")
        return result("none_found", "The wall-time budget expired; only completed cases are counted.")
    except MemoryError:
        return result("error", "A bounded allocation failed.")
    except (ArithmeticError, ValueError, RuntimeError) as exc:
        return result("error", f"{type(exc).__name__}: {exc}.")


if __name__ == "__main__":
    print(json.dumps(run(), separators=(",", ":")))
```
