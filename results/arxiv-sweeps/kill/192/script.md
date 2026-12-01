```python
import json
import time
from math import isqrt

DEADLINE = time.monotonic() + 880


def check_time():
    if time.monotonic() >= DEADLINE:
        raise TimeoutError


def is_odd_prime(p):
    if p < 3 or p % 2 == 0:
        return False
    for d in range(3, isqrt(p) + 1, 2):
        check_time()
        if p % d == 0:
            return False
    return True


def certify(n):
    if n <= 3 or n % 2 == 0:
        raise ValueError("The candidate is outside the conjecture's domain.")

    # Independently enumerate odd p instead of powers, and exhibit a proper
    # divisor whenever n - p is a power of two with exponent at least one.
    factors = []
    for p in range(n - 2, 2, -2):
        check_time()
        power = n - p
        if power & (power - 1):
            continue
        for d in range(2, p):
            check_time()
            if p % d == 0:
                factors.append({"k": power.bit_length() - 1,
                                "difference": p, "divisor": d})
                break
        else:
            raise ValueError(f"Verification found the representation {n} = {p} + {power}.")
    return {"n": n, "composite_differences": factors}


def result(status, last, note, witness=None):
    checked = f"all odd integers n with 5 <= n <= {last}" if last >= 5 else "no completed cases"
    return {"status": status, "checked": checked, "witness": witness, "note": note}


def search():
    last = 3
    try:
        # No finite checked range was reported; start with the least eligible n.
        for n in range(5, 128, 2):
            check_time()
            represented = False
            power = 2
            # Strict reading: k >= 1 and p is an odd prime, hence p >= 3.
            while power <= n - 3:
                check_time()
                if is_odd_prime(n - power):
                    represented = True
                power *= 2
            if not represented:
                witness = certify(n)
                return result("counterexample", n,
                              "Every admissible difference has a verified proper divisor.", witness)
            last = n
    except TimeoutError:
        return result("none_found", last, "The time budget expired before the next case was completed.")
    except ValueError as exc:
        return result("error", last, str(exc))
    return result("none_found", last, "Every checked integer has a representation.")


if __name__ == "__main__":
    print(json.dumps(search()))
```
