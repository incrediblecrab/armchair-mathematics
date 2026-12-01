```python
from time import monotonic

DEADLINE = monotonic() + 870  # Leave 30 seconds for shutdown and reporting.

import json
from math import isqrt


BOUND = 20_000_000
BLOCK = 1_000_000
W = frozenset({
    17, 24, 232, 400, 997, 3477, 4250, 13734, 29680, 47260,
    71842, 71925, 217190, 367220,
})

# Strict reading: exclude W unconditionally; test coverage, not wildness,
# and only for positive m with prime 24*m+1. Each alternative has its own
# nonnegative parameters. Unused r is immaterial. The /3 terms are exact
# divisions since h == 1 mod 3; only H contains a floor.


class TimeLimit(Exception):
    pass


def tick():
    if monotonic() >= DEADLINE:
        raise TimeLimit


def literal(i, r, x, y, z):
    """Direct definitions, independent of the search coefficient tables."""
    U = z + 1

    def L(A, B):
        return U*A*B - x

    def H(q):
        return 16*y + (2*q)//3 + z*(24*y + q)

    if i == 1:  return L(4*x+3, 24*y+5) - y - 1
    if i == 2:  return L(12*x+1, 8*y+7) - y - 1
    if i == 3:  return L(4*x+1, 24*y+17) - y - 1
    if i == 4:  return L(12*x+5, 24*y+13) - y - 1
    if i == 5:  return L(12*x+7, 8*y+3) - y - 1
    if i == 6:  return L(12*x+11, 24*y+1) - y - 1
    if i == 7:  return 2*L(4*x+3, 24*y+11) - y - 2
    if i == 8:  return 2*L(12*x+7, 24*y+19) - y - 2
    if i == 9:  return 2*L(12*x+11, 8*y+1) - y - 2
    if i == 10: return 2*L(12*x+5, 8*y+1) - y - 1
    if i == 11: return 2*L(12*x+1, 24*y+19) - y - 1
    if i == 12: return 2*L(4*x+1, 24*y+11) - y - 1

    if i == 13: return x-y + (4*x+1)*H(5)
    if i == 14: return 7*x-y + (12*x+1)*H(13)
    if i == 15: return 7*x-y+4 + (12*x+7)*H(1)
    if i == 16: return 3*x-y+1 + (12*x+7)*H(17)
    if i == 17: return 2*x-y + 2*(4*x+1)*H(11)
    if i == 18: return 5*y-2*x + 2*(8*x+3+z*(12*x+5))*(8*y+3) + 1
    if i == 19: return 2*x-y + 2*(4*x+3)*H(11) + 1
    if i == 20: return 5*y + 2*((8*x+7+z*(12*x+11))*(8*y+3)-x)

    s, h = 2**r, 4**r
    if i == 21: return s*(2*x+1)*(4*H(23)+1) - y - 1
    if i == 22: return 4*h*(2*(6*x+5)*H(7)+7*x+6) - y - (2*h+1)//3
    if i == 23: return 2*h*(2*(6*x+1)*H(7)+7*x+1) - y + (h-1)//3
    if i == 24: return 4*s*U*(2*x+1)*(24*y+23) - y - s*(2*x+1) - 1
    if i == 25: return 8*h*U*(6*x+1)*(24*y+7) - y - 4*h*x - (2*h+1)//3
    if i == 26: return 8*h*U*(6*x+5)*(8*y+5) - y - 4*h*x - (10*h+2)//3
    if i == 27: return 4*h*U*(6*x+1)*(8*y+5) - y - 2*h*x - (h+2)//3
    if i == 28: return 4*h*U*(6*x+5)*(24*y+7) - y - 2*h*x - (5*h+1)//3
    raise ValueError(f"unknown function {i}")


def product_poly(t, a, b, c, d, e, f, dx, dy, k):
    # t*(a*x+b)*(c*y+d+z*(e*y+f)) + dx*x + dy*y + k.
    # Monomial indices are bit masks: x=1, y=2, z=4.
    return (t*b*d+k, t*a*d+dx, t*b*c+dy, t*a*c,
            t*b*f, t*a*f, t*b*e, t*a*e)


def u_poly(t, a, b, c, d, dx, k):
    return product_poly(t, a, b, c, d, c, d, dx, -1, k)


def h_poly(t, a, b, q, dx, k):
    return product_poly(t, a, b, 16, (2*q)//3, 24, q, dx, -1, k)


L_ROWS = (
    (1, 4, 3, 24, 5, 1),   (1, 12, 1, 8, 7, 1),
    (1, 4, 1, 24, 17, 1),  (1, 12, 5, 24, 13, 1),
    (1, 12, 7, 8, 3, 1),   (1, 12, 11, 24, 1, 1),
    (2, 4, 3, 24, 11, 2),  (2, 12, 7, 24, 19, 2),
    (2, 12, 11, 8, 1, 2),  (2, 12, 5, 8, 1, 1),
    (2, 12, 1, 24, 19, 1), (2, 4, 1, 24, 11, 1),
)


def coefficients(i, r):
    if 1 <= i <= 12:
        t, a, b, c, d, sub = L_ROWS[i-1]
        return u_poly(t, a, b, c, d, -t, -sub)
    if i == 13: return h_poly(1, 4, 1, 5, 1, 0)
    if i == 14: return h_poly(1, 12, 1, 13, 7, 0)
    if i == 15: return h_poly(1, 12, 7, 1, 7, 4)
    if i == 16: return h_poly(1, 12, 7, 17, 3, 1)
    if i == 17: return h_poly(2, 4, 1, 11, 2, 0)
    if i == 19: return h_poly(2, 4, 3, 11, 2, 1)
    if i in (18, 20):
        d, f, k = (3, 5, 1) if i == 18 else (7, 11, 0)
        p = product_poly(2, 8, 3, 8, d, 12, f, 5, -2, k)
        return p[0], p[2], p[1], p[3], p[4], p[6], p[5], p[7]

    s, h = 1 << r, 1 << (2*r)
    if i == 21: return product_poly(s, 2, 1, 64, 61, 96, 92, 0, -1, -1)
    if i == 22: return h_poly(8*h, 6, 5, 7, 28*h, 24*h-(2*h+1)//3)
    if i == 23: return h_poly(4*h, 6, 1, 7, 14*h, 2*h+(h-1)//3)
    if i == 24: return u_poly(4*s, 2, 1, 24, 23, -2*s, -s-1)
    if i == 25: return u_poly(8*h, 6, 1, 24, 7, -4*h, -((2*h+1)//3))
    if i == 26: return u_poly(8*h, 6, 5, 8, 5, -4*h, -((10*h+2)//3))
    if i == 27: return u_poly(4*h, 6, 1, 8, 5, -2*h, -((h+2)//3))
    if i == 28: return u_poly(4*h, 6, 5, 24, 7, -2*h, -((5*h+1)//3))
    raise ValueError(f"unknown function {i}")


def checked_poly(i, r):
    p = coefficients(i, r)
    if min(p[1:]) <= 0:
        raise ArithmeticError(f"nonpositive coefficient for function {i}, r={r}")
    # Both sides are affine in each variable separately, so agreement at
    # these eight corners proves agreement throughout the parameter domain.
    for mask in range(8):
        value = sum(p[j] for j in range(8) if (j & mask) == j)
        if value != literal(i, r, mask & 1, (mask >> 1) & 1, mask >> 2):
            raise ArithmeticError(f"coefficient mismatch for function {i}, r={r}")
    return p


def strike(flags, lo, hi, first, step):
    if first < lo:
        first = lo + (first - lo) % step
    if first <= hi:
        if first + step > hi:
            flags[first-lo] = 0
        else:
            flags[first-lo::step] = bytes((hi-first)//step + 1)


def mark_values(flags, lo, hi, p):
    # Every triple occurs in at least one ordering u <= v <= w. Enumerate
    # only its two smaller coordinates; all allowed w form one progression.
    for i, j, k in ((1, 2, 4), (1, 4, 2), (2, 1, 4),
                    (2, 4, 1), (4, 1, 2), (4, 2, 1)):
        u = 0
        while True:
            tick()
            # At fixed u the polynomial is C + D*v + E*w + G*v*w.
            C, D = p[0] + p[i]*u, p[j] + p[i | j]*u
            E, G = p[k] + p[i | k]*u, p[j | k] + p[7]*u
            if C + (D+E)*u + G*u*u > hi:
                break
            v = u
            while True:
                tick()
                step = E + G*v
                first = C + D*v + step*v
                if first > hi:
                    break
                strike(flags, lo, hi, first, step)
                v += 1
            u += 1


def prime_table(limit):
    table = bytearray(b"\x01") * (limit+1)
    table[:2] = b"\x00\x00"
    for p in range(2, isqrt(limit)+1):
        tick()
        if table[p]:
            table[p*p::p] = bytes((limit-p*p)//p + 1)
    return table


def search_block(lo, hi, primes):
    flags = bytearray(b"\x01") * (hi-lo+1)
    for p in range(5, isqrt(24*hi+1)+1):
        tick()
        if primes[p]:
            # p^2 == 1 mod 24. Starting at p^2 avoids deleting p itself;
            # increasing m by p visits every subsequent multiple in this class.
            strike(flags, lo, hi, (p*p-1)//24, p)
    for m in W:
        if lo <= m <= hi:
            flags[m-lo] = 0

    for i in range(1, 29):
        r = 0
        while True:
            tick()
            p = checked_poly(i, r)
            # For 21..28 the minimum is strictly increasing in s or h.
            if p[0] > hi:
                break
            mark_values(flags, lo, hi, p)
            if i <= 20:
                break
            r += 1
    return flags.find(b"\x01")


def plane_represents(f, m):
    # Independent verifier: with one coordinate fixed, obtain
    # f(i,j) = a*i*j + b*i + c*j + d directly from its definition.
    d = f(0, 0)
    if d > m:
        return False
    b, c = f(1, 0)-d, f(0, 1)-d
    a = f(1, 1)-b-c-d
    if min(a, b, c) <= 0:
        raise ArithmeticError("invalid bilinear factorization")

    # (a*i+c)*(a*j+b) = N. One positive factor must be <= isqrt(N).
    N = a*(m-d) + b*c
    root = isqrt(N)
    for start, other, swap in ((c, b, False), (b, c, True)):
        for factor in range(start, root+1, a):
            tick()
            partner, rem = divmod(N, factor)
            if rem or partner < other or (partner-other) % a:
                continue
            i, j = (factor-start)//a, (partner-other)//a
            if swap:
                i, j = j, i
            if f(i, j) != m:
                raise ArithmeticError("factor pair failed direct substitution")
            return True
    return False


def independently_refutes(m):
    if m <= 0 or m in W:
        return False
    n = 24*m + 1
    for divisor in range(2, isqrt(n)+1):
        tick()
        if n % divisor == 0:
            return False

    for i in range(1, 29):
        r = 0
        while True:
            tick()

            def f(x, y, z):
                return literal(i, r, x, y, z)

            if f(0, 0, 0) > m:
                break
            # Any representing triple has a smallest coordinate t, hence
            # f(t,t,t) <= m. Test all three planes containing that coordinate.
            t = 0
            while True:
                tick()
                if f(t, t, t) > m:
                    break
                if (plane_represents(lambda y, z: f(t, y, z), m) or
                    plane_represents(lambda x, z: f(x, t, z), m) or
                    plane_represents(lambda x, y: f(x, y, t), m)):
                    return False
                t += 1
            if i <= 20:
                break
            r += 1
    return True


def result(status, last, note, witness=None):
    checked = (f"All m in [1, {last}] outside W with 24*m+1 prime"
               if last else "Empty range")
    return {"status": status, "checked": checked, "witness": witness, "note": note}


def main():
    last, pending = 0, None
    try:
        primes = prime_table(isqrt(24*BOUND+1))
        for lo in range(1, BOUND+1, BLOCK):
            tick()
            hi = min(lo+BLOCK-1, BOUND)
            offset = search_block(lo, hi, primes)
            if offset >= 0:
                pending = lo + offset
                last = pending - 1
                if not independently_refutes(pending):
                    raise ArithmeticError(f"independent verification rejected m={pending}")
                return result("counterexample", pending,
                              "Trial division and independent exhaustive testing confirm the witness.",
                              {"m": pending, "24m+1": 24*pending+1})
            last = hi
        return result("none_found", last, "Every eligible integer in the stated range was covered.")
    except TimeLimit:
        if pending is not None:
            return result("error", last, f"Independent verification of m={pending} timed out.")
        return result("none_found", last, "The time guard stopped the search at the indicated certified prefix.")
    except (ArithmeticError, ValueError, IndexError, MemoryError) as exc:
        return result("error", last, f"The search stopped with {type(exc).__name__}: {exc}.")


if __name__ == "__main__":
    print(json.dumps(main()))
```
