```python
from time import monotonic

DEADLINE = monotonic() + 880  # Leave time for final reporting.
import json
from math import isqrt

LO = 10**9 + 1
HI = 10**9 + 1000


class TimeLimit(Exception):
    pass


def check_time():
    if monotonic() >= DEADLINE:
        raise TimeLimit


def search_interval(pending):
    # Strict domain: n > 0; all five variables are arbitrary integers,
    # including zero. Taking absolute values preserves every summand.
    root = isqrt(HI)

    def sweep(c, a, b, j0, k0):
        """Mark every target c + a*j² + b*k² with j >= j0 and k >= k0."""
        if a < b:
            a, b, j0, k0 = b, a, k0, j0
        room = HI - c - b * k0 * k0
        if room < a * j0 * j0:
            return False

        for j in range(j0, isqrt(room // a) + 1):
            if (j & 127) == 0:
                check_time()
            base = c + a * j * j
            k = isqrt((HI - base) // b)
            n = base + b * k * k
            while k >= k0 and n >= LO:
                check_time()
                if n in pending:
                    pending.remove(n)
                    if not pending:
                        return True
                n -= b * (2 * k - 1)
                k -= 1
        return False

    # x=0 gives exactly the sums of two squares: conversely take t=z=1.
    if sweep(0, 1, 1, 0, 0):
        return

    # Try small parameter boxes first, visiting only the new shell each time.
    prev, cap = 0, 1
    while prev < root:
        check_time()

        # When z*t*u=0 we may set u=0. When y=0 we may instead take
        # (y',z',t',u')=(z,0,t*u,0); if also z=0, n is a square.
        # Thus after x=0 it suffices to cover u=0 with x,y positive,
        # followed by the case in which all five variables are positive.
        for x in range(1, min(cap, isqrt(HI // 2)) + 1):
            check_time()
            xx = x * x
            first = prev + 1 if x <= prev else 1
            last = min(cap, isqrt((HI - xx) // xx))
            for y in range(first, last + 1):
                if (y & 63) == 0:
                    check_time()
                yy = y * y
                if sweep(xx * (1 + yy), xx, yy, 0, 0):
                    return

        # Positive case: z*t <= root and s=min(x,y) satisfies
        # s² <= x*y <= root, s*z <= root, and s*t <= root.
        for z in range(1, cap + 1):
            check_time()
            zz = z * z
            for t in range(1, min(cap, root // z) + 1):
                if (t & 63) == 0:
                    check_time()
                largest = max(z, t)
                first = prev + 1 if largest <= prev else 1
                last = min(cap, isqrt(root), root // largest)
                tt = t * t
                pp = zz * tt
                for s in range(first, last + 1):
                    if (s & 31) == 0:
                        check_time()
                    ss = s * s
                    # x=s, y>=s: sweep y,u.
                    if sweep(ss * (1 + zz), ss + tt, pp, s, 1):
                        return
                    # y=s, x>s: sweep x,u.
                    if sweep(ss * tt, 1 + ss + zz, pp, s + 1, 1):
                        return

        prev, cap = cap, min(root, 4 * cap)


def independent_representation(n):
    """Separate pointwise verification; return a tuple or prove absence."""
    root = isqrt(n)

    for y in range(root + 1):
        if (y & 127) == 0:
            check_time()
        r = n - y * y
        u = isqrt(r)
        if u * u == r:
            return 0, y, 1, 1, u

    for x in range(1, root + 1):
        check_time()
        r = n - x * x
        if r == 0:
            return x, 0, 0, 0, 0
        for k in range(1, isqrt(r) // x + 1):
            if (k & 63) == 0:
                check_time()
            rem = r - (x * k) ** 2

            # y=0, z=k: the remaining term must be (k*t*u)².
            w = isqrt(rem)
            if w * w == rem and w % k == 0:
                return x, 0, k, 1, w // k

            # y=k, z*t*u=0: solve rem=(x*z)²+(k*t)² directly.
            a, b = (x, k) if x >= k else (k, x)
            for i in range(w // a + 1):
                if (i & 127) == 0:
                    check_time()
                v = rem - (a * i) ** 2
                j = isqrt(v)
                if j * j == v and j % b == 0:
                    z, t = (i, j // b) if x >= k else (j // b, i)
                    return x, k, z, t, 0

    # Independently enumerate every positive triple (t,z,u) with z*t*u
    # small enough. With r=n-(z*t*u)², the defining equation implies
    # (x²+t²)(1+y²+z²) = r+t²(1+z²). At least one factor is <= h.
    # Enumerate that side and test the residual in the defining equation.
    for t in range(1, root + 1):
        check_time()
        tt = t * t
        for z in range(1, root // t + 1):
            if (z & 63) == 0:
                check_time()
            p = z * t
            b = 1 + z * z
            for u in range(1, root // p + 1):
                if (u & 31) == 0:
                    check_time()
                r = n - (p * u) ** 2
                h = isqrt(r + tt * b)

                for x in range(1, isqrt(max(0, h - tt)) + 1):
                    if (x & 63) == 0:
                        check_time()
                    xx = x * x
                    rem, coeff = r - xx * b, xx + tt
                    if rem >= coeff and rem % coeff == 0:
                        q = rem // coeff
                        y = isqrt(q)
                        if y * y == q:
                            return x, y, z, t, u

                for y in range(1, isqrt(max(0, h - b)) + 1):
                    if (y & 63) == 0:
                        check_time()
                    yy = y * y
                    rem, coeff = r - tt * yy, b + yy
                    if rem >= coeff and rem % coeff == 0:
                        q = rem // coeff
                        x = isqrt(q)
                        if x * x == q:
                            return x, y, z, t, u
    return None


def coverage(pending):
    # Fixed reporting cost: exactly 1,001 iterations, even after timeout.
    spans = []
    start = None
    for n in range(LO, HI + 2):
        if n <= HI and n not in pending:
            if start is None:
                start = n
        elif start is not None:
            end = n - 1
            spans.append(str(start) if start == end else f"{start}..{end}")
            start = None
    return "Fully decided n (inclusive ranges): " + (", ".join(spans) or "empty")


def main():
    pending = set(range(LO, HI + 1))
    status, witness = "none_found", None
    phase = "interval search"
    note = "Every target in the interval has an integer representation."
    try:
        search_interval(pending)
        if pending:
            phase = "independent verification"
            check_time()
            n = min(pending)
            rep = independent_representation(n)
            if rep is None:
                pending.remove(n)
                status, witness = "counterexample", {"n": n}
                note = "Two exhaustive searches independently exclude every integer representation."
            else:
                x, y, z, t, u = rep
                value = x*x + (x*y)**2 + (x*z)**2 + (y*t)**2 + (z*t*u)**2
                status = "error"
                if value == n:
                    pending.remove(n)
                    note = f"The interval search missed the verified representation {rep} for n={n}."
                else:
                    note = f"The independent verifier returned an invalid representation for n={n}."
    except TimeLimit:
        note = f"The time budget expired during {phase}; unfinished targets are excluded."
    except (ArithmeticError, MemoryError, ValueError) as exc:
        status = "error"
        note = f"The {phase} failed with {type(exc).__name__}: {exc}."

    print(json.dumps({"status": status, "checked": coverage(pending),
                      "witness": witness, "note": note}))


if __name__ == "__main__":
    main()
```
