```python
import time

START = time.monotonic()
SEARCH_END = START + 860
VERIFY_END = START + 880

import json
from fractions import Fraction
from itertools import combinations, combinations_with_replacement


SIZES = (6, 8, 10)


class SearchExpired(Exception):
    pass


class VerificationError(Exception):
    pass


def search_tick():
    if time.monotonic() >= SEARCH_END:
        raise SearchExpired


def verify_tick():
    if time.monotonic() >= VERIFY_END:
        raise VerificationError("Independent verification reached its time limit.")


def scan(x, loss):
    # f(d) = 2^(-loss[d]); every matching weight has denominator dividing 2^scale.
    n = len(x)
    scale = (n // 2) * loss[-1]
    pf_num = best_num = 0
    best_matching = ()
    path = []

    def visit(left, exponent, sign):
        nonlocal pf_num, best_num, best_matching
        search_tick()
        if not left:
            weight_num = 1 << exponent
            pf_num += sign * weight_num
            if weight_num > best_num:
                best_num = weight_num
                best_matching = tuple(path)
            return

        i = left[0]
        for k in range(1, len(left)):
            search_tick()
            j = left[k]
            path.append((i, j))
            visit(left[1:k] + left[k + 1:], exponent - loss[x[j] - x[i]], sign)
            path.pop()
            # Of the k-1 intervening vertices, internally paired ones occur
            # in twos; each other one contributes a crossing with (i,j).
            sign = -sign

    visit(tuple(range(n)), scale, 1)
    # This tests every matching. The first maximizer is also noncrossing:
    # replacing crossing (a,c),(b,d) by (a,b),(c,d) cannot lower the
    # weight and gives an earlier matching in this traversal.
    return pf_num, best_num, best_matching, scale


def verify(x, slopes, matching, pf_num, best_num, scale):
    verify_tick()
    n = len(x)
    if n not in SIZES or x[0] != 0 or x[-1] > 10:
        raise VerificationError("The proposed configuration is outside the search grid.")
    for i, t in enumerate(x):
        verify_tick()
        if type(t) is not int or (i > 0 and x[i - 1] >= t):
            raise VerificationError("The proposed points are not strictly increasing integers.")

    if len(slopes) != 10:
        raise VerificationError("The proposed kernel does not have ten unit-interval slopes.")
    for k, s in enumerate(slopes):
        verify_tick()
        if type(s) is not int or not -3 <= s <= 0 or (k > 0 and slopes[k - 1] > s):
            raise VerificationError("The proposed slopes violate the kernel restrictions.")

    # Strict domain reading: f must be positive on the entire open ray, not
    # merely at the sampled distances. Nonincrease and log-convexity are weak.
    # The constant tail adds slope 0, so h stays convex and nonincreasing;
    # log(f) = log(2)*h and f > 0 everywhere. h(0) only fixes interpolation.
    a = [[0] * n for _ in range(n)]
    for i in range(n):
        verify_tick()
        for j in range(i + 1, n):
            verify_tick()
            d = x[j] - x[i]
            a[i][j] = Fraction(2) ** sum(slopes[:d])
            a[j][i] = -a[i][j]

    used = set()
    for i, j in matching:
        verify_tick()
        if not 0 <= i < j < n or i in used or j in used:
            raise VerificationError("The proposed matching has an invalid or repeated endpoint.")
        used.update((i, j))
    if len(used) != n:
        raise VerificationError("The proposed matching does not cover every vertex.")

    def weight(edges):
        value = Fraction(1)
        for i, j in edges:
            verify_tick()
            value *= a[i][j]
        return value

    # Independent generator: pair the largest remaining vertex, and compute
    # the sign from actual interleavings rather than the expansion sign.
    def by_last(vertices):
        verify_tick()
        if not vertices:
            yield ()
            return
        for k in range(len(vertices) - 1):
            verify_tick()
            edge = (vertices[k], vertices[-1])
            for rest in by_last(vertices[:k] + vertices[k + 1:-1]):
                verify_tick()
                yield rest + (edge,)

    pf = Fraction(0)
    for edges in by_last(tuple(range(n))):
        verify_tick()
        crossings = 0
        for (i, j), (k, l) in combinations(edges, 2):
            verify_tick()
            if i < k < j < l or k < i < l < j:
                crossings += 1
        w = weight(edges)
        pf += -w if crossings % 2 else w

    wm = weight(matching)
    if pf != Fraction(pf_num, 1 << scale) or wm != Fraction(best_num, 1 << scale):
        raise VerificationError("The independent values disagree with the search arithmetic.")
    if not pf < wm:
        raise VerificationError("The independent signed sum does not give a strict violation.")

    return {
        "n": n,
        "x": x,
        "f": {
            "rule": "For r>0, f(r)=2^h(r), h(r)=sum_{k=0}^9 slopes[k]*min(1,max(0,r-k)).",
            "slopes": slopes,
        },
        "matching_1_based": [(i + 1, j + 1) for i, j in matching],
        "pfaffian": str(pf),
        "matching_weight": str(wm),
        "pfaffian_minus_weight": str(pf - wm),
    }


def run():
    done = dict.fromkeys(SIZES, 0)

    def result(status, note, witness=None):
        counts = tuple(done[n] for n in SIZES)
        return {
            "status": status,
            "checked": (
                f"For n=(6,8,10) respectively, completed prefix lengths {counts} "
                "out of (72072,34320,2860) in lexicographic (s0,...,s9,x2,...,xn) "
                "order at each n; integer -3<=s0<=...<=s9<=0 and integer "
                "0=x1<...<xn<=10; f=2^h with continuous h from h(0)=0, slope sk "
                "on each unit interval [k,k+1], and constant tail after 10; "
                "all perfect matchings per completed case."
            ),
            "witness": witness,
            "note": note,
        }

    try:
        # n=2 is equality and n=4 is proved; visit the cheapest open size first.
        for n in SIZES:
            search_tick()
            for slopes in combinations_with_replacement(range(-3, 1), 10):
                search_tick()
                loss = [0]
                for s in slopes:
                    search_tick()
                    loss.append(loss[-1] - s)
                for tail in combinations(range(1, 11), n - 1):
                    search_tick()
                    x = (0,) + tail
                    pf_num, best_num, matching, scale = scan(x, loss)
                    if pf_num < best_num:
                        witness = verify(x, slopes, matching, pf_num, best_num, scale)
                        done[n] += 1
                        return result("counterexample", "The direct signed sum verifies the strict violation.", witness)
                    done[n] += 1
    except SearchExpired:
        return result("none_found", "No strict violation was found in the completed prefixes before the time cutoff.")
    except VerificationError as exc:
        return result("error", str(exc))
    except (ArithmeticError, MemoryError, RecursionError) as exc:
        return result("error", f"The computation stopped with {type(exc).__name__}.")

    return result("none_found", "No strict violation occurred on this finite grid, which does not settle the conjecture.")


if __name__ == "__main__":
    print(json.dumps(run(), separators=(",", ":")))
```
