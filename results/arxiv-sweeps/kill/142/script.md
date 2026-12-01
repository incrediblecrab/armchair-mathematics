```python
import json
import time

LIMIT = 256
DEADLINE = time.monotonic() + 880  # Leave time for cleanup and JSON output.


class TimeUp(Exception):
    pass


def check_time():
    if time.monotonic() >= DEADLINE:
        raise TimeUp


def exception_pairs():
    # Strict reading: j is positive, equal powers are allowed, and only the
    # specified block starts impose constraints; other occurrences are allowed.
    pairs = {}
    i = 0
    while (1 << i) <= LIMIT:
        check_time()
        for p in range(i + 1):
            check_time()
            j = (1 << i) + (1 << p) - 1
            if j > LIMIT:
                break
            pairs[j] = (i, p)
        i += 1
    return pairs


def residues():
    # The last value is the global maximum: it exceeds the previous block's
    # maximum (now the second value of the new block) and all new values.
    # Thus only the penultimate rank needs to be stored.
    old = bytearray(6)
    old[2] = 1  # At j=1 the permutation must be 14325.
    yield 1, 1

    for j in range(2, LIMIT + 1):
        check_time()
        n = 3 * j + 2
        new = bytearray(n + 1)
        prefix = total = 0
        for x in range(1, n - 2):
            check_time()
            # The new block is (a, n-1, c, x, n), with a < x < c < n-1.
            # Inserting x,c,n leaves a's rank unchanged. There are n-2-x
            # choices for c, and deleting the three insertions is the inverse.
            prefix = (prefix + old[x - 1]) % 4
            new[x] = prefix * (n - 2 - x) % 4
            total = (total + new[x]) % 4
        old = new
        yield j, total


def direct_mod4(j):
    # Independent verifier: assign labels from 1..n directly to positions,
    # allowing repetitions for now. Build blocks right-to-left without rank
    # insertion, then use inclusion-exclusion to retain only permutations.
    n = 3 * j + 2
    zero = bytes(n + 1)
    suffix = [bytes([1]) * (n + 1)] * (n + 1)
    # suffix[v][u] counts completions given the first two labels u,v.
    # With zero blocks left, a fixed pair has exactly one completion.
    for _ in range(j):
        check_time()
        extended = [zero] * (n + 1)
        above = bytearray(n + 1)
        for v in range(n - 1, 3, -1):
            check_time()
            row = bytearray(v)
            total = 0
            # Literally, (u,v,c,x,y) has order 14325 iff u<x<c<v<y.
            # The suffix starts at (x,y). Sum over y>v, then all c between
            # x and v, then all x>u. Both scans have shrinking active ranges.
            for x in range(v - 2, 1, -1):
                check_time()
                above[x] = (above[x] + suffix[v + 1][x]) % 4
                total = (total + (v - x - 1) * above[x]) % 4
                row[x - 1] = total
            extended[v] = row
        suffix = extended

    # The first label is the global minimum, by the block inequalities.
    # Adding assignments with minimum n-k+1 therefore gives the cumulative
    # count on the top k labels, equal by order-isomorphism to the count on
    # ANY fixed k-label subset. Inclusion-exclusion forces all n labels to
    # appear, hence each appears exactly once in the n positions.
    bounded = answer = 0
    choose = 1
    for k in range(1, n + 1):
        check_time()
        choose = choose * (n - k + 1) // k
        u = n - k + 1
        for v in range(u + 1, n + 1):
            check_time()
            bounded = (bounded + suffix[v][u]) % 4
        term = choose * bounded
        answer += -term if (n - k) % 2 else term
    return answer % 4


def result(status, last, witness, note):
    checked = (f"All integers 1 <= j <= {last}, inclusive, in increasing order"
               if last else "No positive index completed")
    return {"status": status, "checked": checked, "witness": witness, "note": note}


def search():
    last = 0
    candidate = None
    try:
        pairs = exception_pairs()
        for j, residue in residues():
            check_time()
            exceptional = j in pairs
            if (residue != 0) != exceptional:
                candidate = j
                verified = direct_mod4(j)
                # Since j+1 >= 2, one set bit means two equal powers, and
                # two set bits mean two distinct powers.
                verified_exception = bin(j + 1).count("1") in (1, 2)
                if verified != residue or verified_exception != exceptional:
                    return result("error", last, None,
                                  f"Independent verification disagreed at j={j}.")
                witness = {"j": j, "permutation_size": 3 * j + 2,
                           "N_mod_4": verified, "exceptional": exceptional,
                           "exponents_i_p": pairs.get(j)}
                return result("counterexample", j, witness,
                              "The independently verified residue refutes the stated divisibility rule.")
            last = j
    except TimeUp:
        if candidate is not None:
            return result("error", last, None,
                          f"The cutoff interrupted verification at j={candidate}.")
        return result("none_found", last, None,
                      "The wall-time cutoff stopped the search at the indicated prefix.")
    except (ArithmeticError, IndexError, MemoryError, ValueError) as exc:
        return result("error", last, None, f"The search failed with {type(exc).__name__}: {exc}.")
    return result("none_found", last, None,
                  "Every computed residue agrees with the stated divisibility rule.")


if __name__ == "__main__":
    print(json.dumps(search()))
```
