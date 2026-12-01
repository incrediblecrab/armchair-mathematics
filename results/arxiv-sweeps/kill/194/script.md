```python
import json
import time
from fractions import Fraction as Q

DEADLINE = time.monotonic() + 870
MAX_PERIOD_DIGIT = 64
MAX_DEPTH = 32


def check_time():
    if time.monotonic() >= DEADLINE:
        raise TimeoutError


# No numerical range was reported. Start with the least constant rule, r=1,
# and empty-prefix, period-one alternating words, smallest digit first.
def screen(m):
    t = Q(m, m * (m - 1) + 1)  # Fixed point of H_{1,m}.
    prefix = []
    for _ in range(MAX_DEPTH):
        check_time()
        # The positive cylinder is (1/j, 1/(j-1)], not [1/j, 1/(j-1)).
        j = t.denominator // t.numerator + 1
        prefix.append(j)
        t = (j * t - 1) * (j - 1)
        if t == 1:
            # Positive tail 2^infinity has alternating value 2/3.
            # The common prefix is injective, so screen just the last digit:
            # compare H_j(2/3) with the adjacent branch limit H_{j-1}(0).
            if j > 2 and (j - Q(2, 3)) / (j * (j - 1)) != Q(1, j - 2):
                return prefix
            break
    return None


# Independent forward verifier: compose the defining maps as origin + slope*t.
def cylinder(prefix, alternating):
    origin, slope = Q(0), Q(1)
    for j in prefix:
        check_time()
        if type(j) is not int or j <= 1:
            raise ValueError("digit outside the constant rule's domain")
        den = j * (j - 1)
        origin += slope * Q(j if alternating else j - 1, den)
        slope = (-slope if alternating else slope) / den
    return origin, slope


def periodic_value(j, alternating):
    origin, slope = cylinder((j,), alternating)
    # |slope| <= 1/2, so iteration from zero converges to this fixed point.
    return origin / (1 - slope)


def verify(m, prefix):
    check_time()
    # Read "has an alternating representation" literally: any infinite allowed
    # word suffices. Discontinuity there alone refutes the conjunction; no
    # assertion about a full one-sided limit or monotonicity is needed.
    b = periodic_value(m, True)
    u, v = periodic_value(2, False), periodic_value(2, True)
    a, s = cylinder(prefix, False)
    x = a + s * u
    a, s = cylinder(prefix, True)
    fx = a + s * v
    if not (0 < b < 1 and x == b and 0 <= u <= 1 and 0 <= v <= 1):
        raise ValueError("interior point or infinite-word values did not verify")

    if not prefix or prefix[-1] <= 2:
        raise ValueError("no allowed adjacent digit")
    neighbor = prefix[:-1] + [prefix[-1] - 1]
    lx, sx = cylinder(neighbor, False)
    ly, sy = cylinder(neighbor, True)

    # Append k,2^infinity for EVERY integer k >= 2. Directly from the maps,
    # A_k(u)=(k-1+u)/(k(k-1)) and H_k(v)=(k-v)/(k(k-1)) both belong to
    # [1/k,1/(k-1)]. Thus X_k=lx+sx*A_k(u) and F(X_k)=ly+sy*H_k(v)
    # satisfy the bounds below, proving convergence without finite sampling.
    if lx != x or sx <= 0 or lx + sx > 1:
        raise ValueError("in-domain approach from the right did not verify")
    if ly == fx:
        raise ValueError("sequence limit does not refute continuity")

    return {
        "rule": "r(h)=1 for every finite positive-integer word, including empty",
        "x": str(x),
        "alternating_word_for_x": {"prefix": [], "period": [m]},
        "positive_word_for_x": {"prefix": prefix, "period": [2]},
        "F(x)": str(fx),
        "sequence": {
            "parameter": "integer k >= 2",
            "positive_word_for_X_k": {"prefix": neighbor + ["k"], "period": [2]},
            "X_k_limit": str(lx),
            "F(X_k)_limit": str(ly),
            "bounds": [
                f"0 < X_k-x <= ({sx})/(k-1)",
                f"|F(X_k)-({ly})| <= ({abs(sy)})/(k-1)",
            ],
        },
    }


def result(status, last, witness, note):
    checked = "No completed candidates."
    if last >= 2:
        checked = (
            f"Constant rule r=1; alternating words m^infinity for every integer "
            f"2 <= m <= {last}; positive decoding until residual 1 or {MAX_DEPTH} "
            f"digits, testing the adjacent-branch sequence at each endpoint reached."
        )
    return {"status": status, "checked": checked, "witness": witness, "note": note}


def run():
    last = 1
    try:
        for m in range(2, MAX_PERIOD_DIGIT + 1):
            check_time()
            prefix = screen(m)
            if prefix is not None:
                witness = verify(m, prefix)
                return result("counterexample", m, witness,
                              "The point has an alternating representation, but the sequence disproves continuity there.")
            last = m
    except TimeoutError:
        return result("none_found", last, None, "The time budget expired before a counterexample was verified.")
    except (ValueError, ArithmeticError) as exc:
        return result("error", last, None, f"Exact computation failed: {exc}.")
    return result("none_found", last, None, "No counterexample was found in the stated search.")


if __name__ == "__main__":
    print(json.dumps(run(), separators=(",", ":")))
```
