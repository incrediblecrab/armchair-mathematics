```python
#!/usr/bin/env python3
import time

START = time.monotonic()

import json
from math import isqrt

# No composite range was reported; search the suggested interval in ascending order.
LIMIT = 10_000_000
SEARCH_END = START + 720  # Reserve time for independent verification.
VERIFY_END = START + 880


def check_time(deadline):
    if time.monotonic() >= deadline:
        raise TimeoutError


def odd_composite_sieve():
    # Entry i represents 2*i+1. The table uses 5 MB; survivors are not stored.
    marked = bytearray((LIMIT + 1) // 2)
    for p in range(3, isqrt(LIMIT) + 1, 2):
        check_time(SEARCH_END)
        if not marked[p // 2]:
            first = (p * p) // 2
            marked[first::p] = b"\x01" * len(range(first, len(marked), p))
    return marked


def multiply(a, b, n):
    r = len(a)
    c = [0] * (2 * r - 1)
    # All coefficient loops are short: lcm(1,...,32) > LIMIT**2 implies r <= 32.
    for i, x in enumerate(a):
        check_time(SEARCH_END)
        for j, y in enumerate(b):
            c[i + j] += x * y
    for k in range(r, len(c)):
        c[k - r] += 2 * c[k]
    return [c[i] % n for i in range(r)]


def difference(n, r):
    acc = [1] + [0] * (r - 1)
    base = [1, 1] + [0] * (r - 2)
    e = n
    while e:
        check_time(SEARCH_END)
        if e & 1:
            acc = multiply(acc, base, n)
        e >>= 1
        if e:
            base = multiply(base, base, n)

    q, s = divmod(n, r)
    acc[0] = (acc[0] - 1) % n
    acc[s] = (acc[s] - pow(2, q, n)) % n  # Subtract both terms even if s == 0.
    return acc


def verify(n, r):
    if n <= 3 or n % 2 == 0:
        raise ArithmeticError("The candidate is outside the stated domain.")

    for p in range(2, isqrt(n) + 1):
        check_time(VERIFY_END)
        if n % p == 0:
            break  # The first divisor found is necessarily a proper prime factor.
    else:
        raise ArithmeticError("Trial division found the candidate to be prime.")

    m = n * (n - 1)
    if r < 1 or m % r == 0:
        raise ArithmeticError("The reported r is not a positive nondivisor.")
    for d in range(1, r):
        check_time(VERIFY_END)
        if m % d != 0:
            raise ArithmeticError("A smaller positive nondivisor exists.")

    # Direct definition, independent of convolution, binary powering, and divmod:
    # multiply lhs by 1+X and the monomial weight*X**degree by X, n times.
    lhs = [1] + [0] * (r - 1)
    degree, weight, fermat = 0, 1, 1
    for k in range(n):
        if (k & 255) == 0:
            check_time(VERIFY_END)
        wrap = 2 * lhs[-1]
        for j in range(r - 1, 0, -1):
            lhs[j] = (lhs[j] + lhs[j - 1]) % n
        lhs[0] = (lhs[0] + wrap) % n

        degree += 1
        if degree == r:
            degree, weight = 0, (2 * weight) % n
        if k != 0:  # Exactly n-1 modular doublings.
            fermat = (2 * fermat) % n

    vector = [(x - int(j == 0) - (weight if j == degree else 0)) % n
              for j, x in enumerate(lhs)]
    check_time(VERIFY_END)
    if fermat != 1 or any(vector):
        raise ArithmeticError("Independent verification rejected the candidate.")
    return {"n": n, "prime_factor": p, "r": r,
            "fermat_residue": fermat, "vector": vector}


def result(status, last, note, witness=None):
    checked = (
        f"All odd composite n in [5, {last}], including perfect powers; "
        "Fermat failures eliminated and quotient-ring equality tested for every survivor"
        if last >= 5 else "Empty range; no candidate completed"
    )
    return {"status": status, "checked": checked, "witness": witness, "note": note}


def search():
    last = 3
    verifying = False
    try:
        marked = odd_composite_sieve()
        for n in range(5, LIMIT + 1, 2):
            check_time(SEARCH_END)
            if marked[n // 2] and pow(2, n - 1, n) == 1:
                # Strict reading: r ranges over all positive integers, not just
                # primes or integers coprime to n; 1 always divides the product.
                m, r = n * (n - 1), 2
                while m % r == 0:
                    check_time(SEARCH_END)
                    r += 1
                if not any(difference(n, r)):
                    verifying = True
                    witness = verify(n, r)
                    return result("counterexample", n,
                                  "The verified vector is left minus right modulo n in ascending degree.",
                                  witness)
            last = n
        return result("none_found", LIMIT, "No counterexample occurs in the checked interval.")
    except TimeoutError:
        if verifying:
            return result("error", last, "The time cutoff interrupted independent verification.")
        return result("none_found", last, "The search cutoff was reached after the stated prefix.")
    except ArithmeticError as exc:
        return result("error", last, str(exc))
    except MemoryError:
        return result("error", last, "A memory allocation failed.")


if __name__ == "__main__":
    print(json.dumps(search()))
```
