```python
import json
import time

DEADLINE = time.monotonic() + 870
MAX_F = 24


def check_time():
    if time.monotonic() >= DEADLINE:
        raise TimeoutError


def screen(mask):
    # Bit h-1 of mask denotes gap h; in the arithmetic below bit x denotes x.
    f = mask.bit_length()
    c = f + 1
    gaps = mask << 1
    positive = ((1 << (2 * c)) - 2) & ~gaps  # Positive members below 2*c.

    sums = 0
    for a in range(1, 2 * c):
        check_time()
        if positive & (1 << a):
            sums |= positive << a

    # Zero preserves membership, and closure can fail only at a gap.
    if sums & gaps:
        return None
    # Every x >= 2*c splits as c + (x-c), both positive members.
    e = bin(positive & ~sums).count("1")
    g = bin(mask).count("1")
    n = f - (g - 1)  # Of 0,...,f-1, exactly g-1 are gaps.
    return f, n, g, e


def verify(gaps, expected):
    # Independent membership and summand tests on the explicit gap set.
    h = set(gaps)
    if not h or any(type(x) is not int or x <= 0 for x in h):
        raise ValueError("The witness must have nonempty, positive integer gaps.")
    f = max(h)
    m = 1
    while m in h:
        check_time()
        m += 1

    # For x > f+m, x = m + (x-m) is a decomposition in the complement.
    # This leaves a finite interval containing every gap and every possible atom.
    atoms = []
    n = 1  # Zero belongs to the complement and strictly precedes f.
    for x in range(1, f + m + 1):
        check_time()
        if x < f and x not in h:
            n += 1
        for a in range(1, x // 2 + 1):
            check_time()
            if a not in h and x - a not in h:
                if x in h:
                    raise ValueError("The witness complement is not closed under addition.")
                break
        else:
            if x not in h:
                atoms.append(x)

    g, e = len(h), len(atoms)
    if (f, n, g, e) != expected or n * e >= n + g + 1:
        raise ValueError("Direct verification did not confirm the proposed refutation.")
    return {"d": 1, "order": "usual integer order", "gaps": sorted(h),
            "F": f, "n": n, "g": g, "e": e, "atoms": atoms,
            "lhs": n * e, "rhs": n + g + 1}


def search():
    last = 0

    def result(status, witness, note):
        checked = (f"d=1, usual order; gap masks 1 through {last} inclusive "
                   "(bit h-1 denotes gap h), rejecting nonclosed complements."
                   if last else "No candidate completed.")
        return {"status": status, "checked": checked, "witness": witness, "note": note}

    # One dimension suffices to refute a universal claim. Its usual order is
    # an additive well-order with 0 least and finite strict initial segments.
    # Search nonempty H only: no comparison with the out-of-domain sentinel
    # is needed. Read the formula strictly as n*e >= n+g+1, not n*e >= n+g.
    try:
        # Increasing masks exhaust each largest gap before advancing to the next.
        # range is lazy; only the current candidate is stored.
        for mask in range(1, 1 << MAX_F):
            check_time()
            counts = screen(mask)
            if counts is not None:
                f, n, g, e = counts
                if n * e < n + g + 1:
                    gaps = [h for h in range(1, f + 1) if mask & (1 << (h - 1))]
                    witness = verify(gaps, counts)
                    last = mask
                    return result("counterexample", witness,
                                  f"The verified counts give n*e = {n*e} < {n+g+1} = n+g+1.")
            last = mask
    except TimeoutError:
        return result("none_found", None, "The search stopped at its time budget.")
    except ValueError as exc:
        return result("error", None, str(exc))

    return result("none_found", None, "The bounded search finished without a refutation.")


if __name__ == "__main__":
    print(json.dumps(search()))
```
