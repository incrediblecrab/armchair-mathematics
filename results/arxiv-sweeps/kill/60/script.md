```python
import json
import time
from math import gcd

MAX_N = 60
DEADLINE = time.monotonic() + 870  # Leave time to unwind and print.


class TimeLimit(Exception):
    pass


def tick():
    if time.monotonic() >= DEADLINE:
        raise TimeLimit


def shapes():
    # Cheapest polynomial degrees first. For fixed area and k, N is unique.
    for area in range(4, MAX_N * MAX_N // 4 + 1):
        tick()
        for k in range(2, MAX_N // 2 + 1):
            tick()
            if k * k > area:
                break
            if area % k == 0:
                n = k + area // k
                if n <= MAX_N:
                    yield area, n, k


def single_divisors(n, k):
    # [r] contains Phi_d once for each d > 1 dividing r. In B, the
    # multiplicity of Phi_d is the floor difference below, always 0 or 1.
    # Thus [a][b] divides B iff both divide individually and gcd(a,b) = 1.
    valid = [True] * (n + 1)
    for d in range(2, n + 1):
        tick()
        if n // d - k // d - (n - k) // d == 0:
            for r in range(d, n + 1, d):
                tick()
                valid[r] = False
    return valid


def gaussian_half(n, k, h):
    # Exact defining product modulo q^(h+1): multiply descending, divide ascending.
    p = [1] + [0] * h
    for j in range(1, k + 1):
        tick()
        t = n - k + j
        for s in range(h, t - 1, -1):
            tick()
            p[s] -= p[s - t]
        for s in range(j, h + 1):
            tick()
            p[s] += p[s - j]
    return p


def increasing_differences(p, a, h):
    # Strict reading: a is the specified first divisor, ties are allowed,
    # u_1 is not compared with u_0, and no extra distinctness is assumed.
    u = [0] * (h + 1)
    delta = [0] * (h + 1)
    increasing = True
    for s in range(h + 1):
        tick()
        # (1-q^a)U = (1-q)B.
        u[s] = p[s] - (p[s - 1] if s else 0)
        if s >= a:
            u[s] += u[s - a]
        delta[s] = u[s] - (u[s - 1] if s else 0)
        if s >= 2 and delta[s] < 0:
            increasing = False
    return delta if increasing else None


def first_failure(delta, b, degree):
    # B and each bracket are reciprocal, so polynomial Q is reciprocal
    # of degree D. The sign rule is symmetric, including at the middle.
    # Q starts 1-q and is monic, hence a polynomial Q must have D >= 2.
    if degree < 2:
        raise ArithmeticError("polynomial degree contradicts the endpoint coefficients")
    q = [0] * (degree // 2 + 1)
    for s in range(len(q)):
        tick()
        q[s] = delta[s] + (q[s - b] if s >= b else 0)
        special = s == 1 or s == degree - 1
        if (special and q[s] != -1) or (not special and q[s] < 0):
            return s, q[s]
    return None


# Independent verifier: literal full numerator and denominator products,
# followed by integer long division, without truncation or reciprocity.
def multiply(p, factor):
    out = [0] * (len(p) + len(factor) - 1)
    for j, y in enumerate(factor):
        tick()
        if y:
            for i, x in enumerate(p):
                tick()
                out[i + j] += x * y
    return out


def exact_divide(num, den):
    if len(num) < len(den) or abs(den[-1]) != 1:
        raise ArithmeticError("unexpected degrees or leading coefficient in verification")
    rem = num[:]
    q = [0] * (len(num) - len(den) + 1)
    for s in range(len(q) - 1, -1, -1):
        tick()
        c = rem[s + len(den) - 1] * den[-1]
        q[s] = c
        if c:
            for j, x in enumerate(den):
                tick()
                rem[s + j] -= c * x
    for x in rem:
        tick()
        if x:
            raise ArithmeticError("independent division left a nonzero remainder")
    return q


def verify(n, k, a, b, s, claimed):
    if not (4 <= n <= MAX_N and 2 <= k <= n // 2 and 2 <= a <= b <= n):
        raise ArithmeticError("witness outside the search domain")
    num, den = [1], [1]
    for j in range(1, k + 1):
        tick()
        num = multiply(num, [1] + [0] * (n - k + j - 1) + [-1])
        den = multiply(den, [1] + [0] * (j - 1) + [-1])
    den_u = multiply(den, [1] * a)
    u = exact_divide(num, den_u)
    q = exact_divide(num, multiply(den_u, [1] * b))

    ud = k * (n - k) - a + 1
    d = ud - b + 1
    if len(u) != ud + 1 or len(q) != d + 1 or u[-1] != 1 or q[-1] != 1:
        raise ArithmeticError("independent degrees or leading coefficients disagree")
    for i in range(2, ud // 2 + 1):
        tick()
        if u[i] < u[i - 1]:
            raise ArithmeticError("independent monotonicity check failed")
    if not 0 <= s <= d or q[s] != claimed:
        raise ArithmeticError("independent witness coefficient disagrees")
    obeys_rule = q[s] == -1 if s in (1, d - 1) else q[s] >= 0
    if obeys_rule:
        raise ArithmeticError("independent coefficient does not refute the rule")


def search():
    count, last = 0, None
    domain = f"4 <= N <= {MAX_N}, 2 <= k <= N//2, 2 <= a <= b <= N"

    def report(status, note, witness=None, complete=False):
        if complete:
            checked = f"All {count} integer quadruples with {domain}"
        elif last is None:
            checked = f"Empty prefix of integer quadruples with {domain}"
        else:
            checked = (f"All {count} integer quadruples with {domain} and "
                       f"(k*(N-k), k, -a, -b) <= {last} lexicographically")
        return {"status": status, "checked": checked, "witness": witness, "note": note}

    try:
        for area, n, k in shapes():
            tick()
            valid = single_divisors(n, k)
            p = gaussian_half(n, k, area // 2)
            # Larger a and b give shorter quotient scans at fixed (N,k).
            for a in range(n, 1, -1):
                tick()
                ready, delta = False, None
                for b in range(n, a - 1, -1):
                    tick()
                    failure = None
                    if valid[a] and valid[b] and gcd(a, b) == 1:
                        if not ready:
                            delta = increasing_differences(p, a, (area - a + 1) // 2)
                            ready = True
                        if delta is not None:
                            d = area - a - b + 2
                            failure = first_failure(delta, b, d)
                            if failure is not None:
                                verify(n, k, a, b, *failure)
                    count += 1
                    last = (area, k, -a, -b)
                    if failure is not None:
                        s, c = failure
                        return report(
                            "counterexample",
                            "Independent exact division confirms both hypotheses and the sign violation.",
                            {"N": n, "k": k, "a": a, "b": b, "D": d, "s": s, "Q_s": c},
                        )
        return report("none_found", "No qualifying quotient violated the sign rule.", complete=True)
    except TimeLimit:
        return report("none_found", "The time guard stopped the search with no verified counterexample in the reported prefix.")
    except Exception as exc:
        return report("error", f"Search stopped on {type(exc).__name__}: {exc}.")


if __name__ == "__main__":
    print(json.dumps(search()))
```
