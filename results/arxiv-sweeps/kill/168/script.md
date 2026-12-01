```python
import time
import json
from itertools import product
from math import isqrt

DEADLINE = time.monotonic() + 850
S = ["a", "b", "b^2", "b^3", "b^4"]


def tick():
    if time.monotonic() >= DEADLINE:
        raise TimeoutError


# Strict reading: one law on an infinite group and the same 0 < p < 1 at
# all three times. Order zero is only a target selector, never a witness.
# Use C2 * C5: alternating nonidentity factor syllables are unique normal
# forms, so (ab)^r are all distinct. S is inverse-closed and generates.
# The step weights are 5 at e and 1 at each s in S, out of 10.
#
# n=1 cannot fail: subadditivity of t^p gives A_2 <= A_1^2, and A_0=1.
# At n=2, C2 * C_m with all nonidentity factor elements as generators has
# ball sizes m+1, 3m-1, m^2+2m-1 at radii 1,2,3 by counting normal forms.
# m=5 is the first m>=2 with a strict reversal: 14^2 < 6*34.
def endpoint_rows():
    sizes = (1, 4)
    empty, prev = 1, {}  # Start at the identity with probability one.
    for j in (1, 2, 3):
        tick()
        new_empty = 5 * empty + prev.get((1, 0), 0) + 4 * prev.get((1, 1), 0)
        row = [(1, new_empty)]
        cur = {}
        for length in range(1, j + 1):
            tick()
            for f in (0, 1):
                g = 1 - f
                # Count paths to ONE word by stripping its last step.
                # Besides holding, a predecessor can drop the last syllable,
                # change it within factor f, or append a syllable of factor g.
                parent = empty if length == 1 else prev.get((length - 1, g), 0)
                count = (parent
                         + (5 + sizes[f] - 1) * prev.get((length, f), 0)
                         + sizes[g] * prev.get((length + 1, g), 0))
                cur[length, f] = count
                mult = sizes[f] ** ((length + 1) // 2) * sizes[g] ** (length // 2)
                row.append((mult, count))
        if sum(mult * count for mult, count in row) != 10 ** j:
            raise ArithmeticError("The compressed endpoint counts failed normalization.")
        yield row
        empty, prev = new_empty, cur


def strict_reversal(rows, k):
    # With d=2^k, sum(count^(1/d)) = 10^(j/d) A_j. These factors
    # cancel in the comparison since 2*2 = 1+3.
    d = 1 << k
    for bits in (16, 32, 64):
        tick()
        bounds = []
        for row in rows:
            tick()
            lo = hi = 0
            for mult, count in row:
                tick()
                z = count << (bits * d)
                for _ in range(k):
                    tick()
                    z = isqrt(z)
                # Iterated floor square roots give the exact floor of
                # 2^bits * count^(1/d).
                lo += mult * z
                hi += mult * (z + 1)
            bounds.append((lo, hi))
        (l1, h1), (l2, h2), (l3, h3) = bounds
        if h2 * h2 < l1 * l3:
            return True
        if l2 * l2 >= h1 * h3:
            return False
    raise ArithmeticError(f"The search bounds did not separate the sides at p=1/{d}.")


def direct_count(target, j):
    # Independent verifier: stream literal step sequences and multiply in
    # the free product. Encode e=0, b^r=r (1<=r<=4), a=5.
    count = 0
    for path in product(range(6), repeat=j):
        tick()
        word = []
        weight = 1
        for s in path:
            tick()
            if s == 0:
                weight *= 5
            elif word and (word[-1] == 5) == (s == 5):
                last = word.pop()
                if s != 5:
                    residue = (last + s) % 5
                    if residue:
                        word.append(residue)
            else:
                word.append(s)
        if tuple(word) == target:
            count += weight
    return count


def verify(k):
    # Independently enclose A_j itself using rational probabilities and
    # integer power comparisons, without using the search rows or isqrt.
    d, bits = 1 << k, 80
    scale = 1 << bits
    bounds = []
    for j in (1, 2, 3):
        tick()
        denominator = 10 ** j
        total = lo = hi = 0
        for length in range(j + 1):
            tick()
            for word in product(range(1, 6), repeat=length):
                tick()
                if any((x == 5) == (y == 5) for x, y in zip(word, word[1:])):
                    continue
                count = direct_count(word, j)
                if not 0 < count <= denominator:
                    raise ArithmeticError("A direct endpoint count was outside its support bounds.")
                total += count
                left, right = 0, scale + 1
                target = count << (bits * d)
                while right - left > 1:
                    tick()
                    mid = (left + right) // 2
                    if denominator * mid ** d <= target:
                        left = mid
                    else:
                        right = mid
                lo += left
                hi += right
        if total != denominator:
            raise ArithmeticError("The directly enumerated probabilities did not sum to one.")
        bounds.append([lo, hi])
    if bounds[1][1] ** 2 >= bounds[0][0] * bounds[2][0]:
        raise ArithmeticError("Direct verification did not certify a strict reversal.")
    return {"common_denominator": scale, "numerator_bounds_for_A1_A2_A3": bounds}


def main():
    completed = []

    def result(status, note, witness=None):
        checked = ("G=C2*C5; S={a,b,b^2,b^3,b^4}; P(e)=1/2 and P(s)=1/10 "
                   "for s in S; n=2; completed p values: " + (", ".join(completed) or "none"))
        return {"status": status, "checked": checked, "witness": witness, "note": note}

    try:
        rows = list(endpoint_rows())  # Only 2j+1 classes per time, not a ball.
        for k in range(1, 9):  # Cheapest dyadic root degrees first.
            tick()
            p = f"1/{1 << k}"
            if not strict_reversal(rows, k):
                completed.append(p)
                continue
            certificate = verify(k)
            completed.append(p)
            witness = {
                "group_presentation": {"generators": ["a", "b"], "relators": ["a^2", "b^5"]},
                "S": S,
                "P": {"e": "1/2", **dict.fromkeys(S, "1/10")},
                "n": 2,
                "p": p,
                "certificate": certificate,
            }
            return result("counterexample",
                          "Direct enumeration certifies A_2^2 < A_1 A_3, hence strict failure of concavity.",
                          witness)
    except TimeoutError:
        return result("none_found", "The time budget expired before another case was fully checked.")
    except ArithmeticError as exc:
        return result("error", str(exc))
    return result("none_found", "No strict reversal occurred at the listed orders.")


if __name__ == "__main__":
    print(json.dumps(main()))
```
