```python
import json
import time
from itertools import count

DEADLINE = time.monotonic() + 890


def check_time():
    if time.monotonic() >= DEADLINE:
        raise TimeoutError


# Let A consist of constant-coefficient exponential sums at ALL complex
# frequencies. It is a domain because it is a ring of entire functions.
# E_p = A[T], with T=z: polynomial-coefficient expansions are unique.
# Indeed, to isolate frequency a, apply (d/dz-b)^(1+deg p_b) for each
# other frequency b. These operators kill the other terms and preserve
# a nonzero leading coefficient in the polynomial at a.
def screen(n, b):
    # f=T is prime: E_p/(T) = A is a domain. Thus if g mod T is nonzero,
    # every common divisor is a unit. Reduction mod T retains frequencies;
    # evaluation at the complex point 0, in contrast, sums their coefficients.
    residue = {0: b}
    residue[n] = residue.get(n, 0) + 1
    if not any(residue.values()) or sum(residue.values()) != 0:
        return None  # Also excludes the identically zero g when n=0, b=-1.

    return {
        "encoding": "Each [c,k,a] denotes c*z^k*exp(a*z); sum the listed terms.",
        "f": [[1, 1, 0]],
        "g": [[1, 0, n], [b, 0, 0]],
        "d": [[1, 0, 0]],
        "s": 0,
    }


def by_degree(terms):
    rows = {}
    for c, k, a in terms:
        check_time()
        if not all(type(v) is int for v in (c, k, a)) or k < 0:
            raise ValueError("Invalid term in the integer witness encoding.")
        row = rows.setdefault(k, {})
        row[a] = row.get(a, 0) + c
        if row[a] == 0:
            del row[a]
        if not row:
            del rows[k]
    return rows


def at_zero(rows):
    value = 0
    for c in rows.get(0, {}).values():
        check_time()
        value += c  # exp(a*0)=1 exactly.
    return value


def verify(w):
    check_time()
    f, g, d = (by_degree(w[key]) for key in ("f", "g", "d"))
    one = {0: 1}  # The element 1 of A, indexed by frequency.
    if w["s"] != 0 or not f or not g or d != {0: one}:
        return False
    if at_zero(f) != 0 or at_zero(g) != 0 or at_zero(d) == 0:
        return False

    # Verify the gcd definition without using the prime test in screen().
    # d=1 divides f and g with quotients f and g. For ANY common divisor h
    # in E_p, write g=h*r and f=h*q in A[T]. If deg_T(g)=0, additivity
    # of degree forces h in A. Then [T^1]f = h*[T^1]q, so if [T^1]f=1,
    # the coefficient [T^1]q is a quotient witnessing h | d in E_p.
    return g.keys() == {0} and f.get(1) == one


def search():
    done = 0

    def result(status, witness, note):
        return {
            "status": status,
            "checked": (
                f"Completed the first {done} parameter pairs for f=z, "
                "g=exp(n*z)+b, d=1, s=0, in order n=0,1,... and "
                "b=-1,+1 within each n; identically zero g discarded."
            ),
            "witness": witness,
            "note": note,
        }

    # No numerical checked range is reported. Test what the finite-exception
    # theorem leaves open: on the strict reading, even one missed zero counts.
    try:
        for n in count():
            check_time()
            for b in (-1, 1):
                check_time()
                w = screen(n, b)
                if w is not None and not verify(w):
                    raise ValueError(f"Independent verification failed for n={n}, b={b}.")
                done += 1
                if w is not None:
                    return result("counterexample", w, "The Ritt gcd 1 misses the common zero 0.")
    except TimeoutError:
        return result("none_found", None, "The time budget expired without a verified counterexample.")
    except ValueError as exc:
        return result("error", None, str(exc))


if __name__ == "__main__":
    print(json.dumps(search()))
```
