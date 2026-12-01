```python
import sys
import time

START = time.monotonic()
sys.dont_write_bytecode = True

import json
from collections import Counter
from fractions import Fraction
from math import gcd

GRIDS = (2, 3, 4)
SEARCH_END = START + 870
VERIFY_END = START + 885


class Cutoff(Exception):
    pass


def poll(deadline=SEARCH_END):
    if time.monotonic() >= deadline:
        raise Cutoff


def entropy_factor(x, d):
    # h(x/d) = log2(d) - log2(V)/d. Python's 0**0 = 1 omits zero terms.
    return x**x * (d - x)**(d - x)


def score_table(d):
    # Bound 256*log2(V) using integers only. Keep one polynomial-size
    # table indexed by probability numerator, never a catalogue of subsets.
    lower = [0] * (d + 1)
    max_error = 0
    for x in range(d // 2 + 1):
        poll()
        v = entropy_factor(x, d)
        shift = max(0, v.bit_length() - 32)
        t = v >> shift
        # t*2**shift <= V < (t+1)*2**shift; bit_length gives rigorous
        # integer log bounds after raising both endpoints to power 256.
        lo = 256 * shift + (t**256).bit_length() - 1
        hi = 256 * shift + ((t + 1)**256).bit_length()
        lower[x] = lower[d - x] = lo
        max_error = max(max_error, hi - lo)
    return lower, max_error


def beats_threshold(qs, t0, t1, k, d, lower, slack):
    ncell = len(qs)
    delta = (sum(lower[x] for x in qs)
             - (ncell - k) * lower[t0] - k * lower[t1])
    # Each side is underestimated by between zero and slack.
    if delta + slack <= 0:
        return False
    if delta - slack > 0:
        return True

    # Overlapping bounds, including ties: compare the exact products.
    counts = Counter(min(x, d - x) for x in qs)
    counts[min(t0, d - t0)] -= ncell - k
    counts[min(t1, d - t1)] -= k
    left = right = 1
    for x, count in counts.items():
        poll()
        if count > 0:
            left *= entropy_factor(x, d)**count
        elif count < 0:
            right *= entropy_factor(x, d)**(-count)
    return left > right


def verify(w):
    # Rebuild from the reported cells, not the search's probability numerators.
    poll(VERIFY_END)
    m = w["m"]
    p = Fraction(w["p"])
    if w["n"] != 2 or m not in GRIDS or not 0 <= 2 * p <= 1:
        return False
    cells = set()
    for a, b in w["A"]:
        poll(VERIFY_END)
        if not (0 <= a < m and 0 <= b < m) or (a, b) in cells:
            return False
        cells.add((a, b))

    area = Fraction(1, m * m)
    mu = len(cells) * area
    redraw = 2 * p
    keep = 1 - redraw
    coeff = {}

    def add(q, weight):
        if not 0 <= q <= 1:
            raise ArithmeticError("invalid conditional probability")
        for z in (q, 1 - q):
            if 0 < z < 1:
                coeff[z] = coeff.get(z, 0) + weight * z

    for a in range(m):
        poll(VERIFY_END)
        for b in range(m):
            poll(VERIFY_END)
            q = Fraction(0)
            for c, e in cells:
                poll(VERIFY_END)
                q += ((keep * (a == c) + redraw / m)
                      * (keep * (b == e) + redraw / m))
            add(q, area)

    # Strict reading: T_mu uses the actual continuous cutoff on Y_1,
    # even when mu cuts through a grid interval. Equality never refutes.
    add(keep + redraw * mu, -mu)
    add(redraw * mu, -(1 - mu))

    # H(T_mu|X) - H(C|X) = sum_z coeff[z]*log2(z).
    common = 1
    for weight in coeff.values():
        poll(VERIFY_END)
        den = weight.denominator
        common = common // gcd(common, den) * den
    top = bottom = 1
    for z, weight in coeff.items():
        poll(VERIFY_END)
        power = weight.numerator * (common // weight.denominator)
        if power:
            a, b = z.numerator, z.denominator
            if power < 0:
                a, b, power = b, a, -power
            top *= a**power
            bottom *= b**power
    poll(VERIFY_END)
    return top > bottom


def result(status, done, note, witness=None):
    total = 15 * sum(1 << (m * m) for m in GRIDS)
    checked = (
        f"First {done} of {total} triples (m,mask,j) in ascending lexicographic "
        "order: n=2, m in {2,3,4}, 0 <= mask < 2^(m*m), 1 <= j <= 15, "
        "p=j/32, f=1_A; bit m*a+b selects zero-based cell (a,b) of the "
        "equal m-by-m grid."
    )
    return {"status": status, "checked": checked, "witness": witness, "note": note}


def search():
    done = 0
    verifying = False
    try:
        # No grid enumeration was reported; start with the cheaper 2-by-2 grid.
        # Intervals are left-closed, right-open except at 1. For f=1_A the
        # independent randomness used to generate C does not affect its value.
        for m in GRIDS:
            poll()
            ncell = m * m
            d = 256 * ncell
            lower, err = score_table(d)
            slack = ncell * err
            for mask in range(1 << ncell):
                poll()
                bits = [(mask >> i) & 1 for i in range(ncell)]
                rows = [sum(bits[a*m:(a+1)*m]) for a in range(m)]
                cols = [sum(bits[b::m]) for b in range(m)]
                k = sum(rows)
                shape = [(rows[a] + cols[b], bits[a*m+b])
                         for a in range(m) for b in range(m)]
                for j in range(1, 16):
                    poll()
                    # K(a,c) = (j + v*1{a=c})/(16*m). Expanding the two
                    # kernels gives q numerators over the common denominator d.
                    v = (16 - j) * m
                    base, linear, square = j*j*k, j*v, v*v
                    qs = [base + linear*s + square*bit for s, bit in shape]
                    t0 = 16 * j * k
                    t1 = t0 + 16 * (16 - j) * ncell
                    if beats_threshold(qs, t0, t1, k, d, lower, slack):
                        verifying = True
                        w = {
                            "n": 2, "m": m, "p": f"{j}/32",
                            "A": [[a, b] for a in range(m) for b in range(m)
                                  if mask & (1 << (m*a + b))],
                        }
                        if not verify(w):
                            return result("error", done,
                                          "Independent verification rejected the candidate.")
                        return result("counterexample", done + 1,
                                      "Direct integration confirms strictly smaller conditional entropy at the same mean.",
                                      w)
                    done += 1
    except Cutoff:
        if verifying:
            return result("error", done, "Independent verification reached its deadline.")
        return result("none_found", done, "The search reached its time cutoff without a verified violation.")
    except (ArithmeticError, ValueError, LookupError, TypeError, MemoryError) as exc:
        return result("error", done, f"The computation failed with {type(exc).__name__}: {exc}.")
    return result("none_found", done, "No strict violation occurred in the enumerated finite family.")


if __name__ == "__main__":
    print(json.dumps(search(), separators=(",", ":")))
```
