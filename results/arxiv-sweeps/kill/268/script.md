```python
#!/usr/bin/env python3
from time import monotonic

START = monotonic()
SEARCH_END = START + 875
VERIFY_END = START + 890

import sys
sys.dont_write_bytecode = True

import json
from functools import lru_cache
from itertools import combinations
from math import comb


class OutOfTime(Exception):
    pass


def check_time(deadline=SEARCH_END):
    if monotonic() >= deadline:
        raise OutOfTime


def deletion_masks(np, n):
    masks = np.empty((4, comb(n, 3)), dtype=np.uint32)
    full = (1 << (n - 3)) - 1
    for h, (i, j, k) in enumerate(combinations(range(n), 3)):
        check_time()
        # Positions counted from the right. The four surviving intervals
        # shift right by 0, 1, 2 and 3 bits, respectively.
        a = (1 << i) - 1
        b = (1 << (j - 1)) - 1
        c = (1 << (k - 2)) - 1
        masks[:, h] = (a, b ^ a, c ^ b, full ^ c)
    return masks


@lru_cache(maxsize=2048)
def contribution(t, count):
    return t ** (t * count)


def batch_products(np, masks, start, stop):
    check_time()
    words = np.arange(start, stop, dtype=np.uint32)[:, None]
    x = words & masks[0]
    for shift in (1, 2, 3):
        check_time()
        x |= (words >> shift) & masks[shift]

    # One row per y, one column per deletion triple. All outputs have
    # length n-3, so packing them as integers preserves leading-zero equality.
    x.sort(axis=1)
    check_time()
    rows, triples = x.shape
    last = np.empty(x.shape, dtype=np.bool_)
    last[:, :-1] = x[:, :-1] != x[:, 1:]
    last[:, -1] = True
    ends = np.flatnonzero(last)
    # Every row ends a run, so differencing flat indices also works at
    # row boundaries. Each difference is exactly one positive e_x(y).
    tallies = np.diff(ends, prepend=-1)
    stride = triples + 1
    keys = (ends // triples) * stride + tallies
    hist = np.bincount(keys, minlength=rows * stride).reshape(rows, stride)

    for row in hist:
        check_time()
        q = 1
        for offset in np.flatnonzero(row[2:]):
            check_time()
            t = int(offset) + 2
            q *= contribution(t, int(row[t]))
        yield q


def literal_product(y, deadline):
    # Independent reference: delete from a string, without packing, sorting,
    # vectorization, or the cached product factors.
    counts = {}
    n = len(y)
    for i in range(n - 2):
        check_time(deadline)
        for j in range(i + 1, n - 1):
            check_time(deadline)
            head = y[:i] + y[i + 1:j]
            for k in range(j + 1, n):
                check_time(deadline)
                x = head + y[j + 1:k] + y[k + 1:]
                counts[x] = counts.get(x, 0) + 1
    q = 1
    for t in counts.values():
        check_time(deadline)
        q *= t ** t
    return q


def verify(n, word, proposed):
    y = format(word, f"0{n}b")
    if (n < 7 or len(y) != n or set(y) - {"0", "1"}
            or ("00" not in y and "11" not in y)):
        raise ValueError("candidate outside the conjectured domain")
    q = literal_product(y, VERIFY_END)
    a = literal_product(("01" * n)[:n], VERIFY_END)
    if q != proposed or a != (n - 2) ** ((n - 2) ** 2) or q > a:
        raise ArithmeticError("independent deletion tally did not confirm the candidate")
    return {"n": n, "y": y, "Q": q}


def search():
    n, pos = 19, 0

    def result(status, note, witness=None):
        ranges = []
        if n > 19:
            ranges.append(f"all nonalternating binary words with 19 <= length < {n}")
        if pos:
            ranges.append(
                f"at length {n}, all nonalternating binary y with "
                f"min(v, {(1 << n) - 1} - v) < {pos}, where v=int(y,2)"
            )
        return {"status": status, "checked": "; ".join(ranges) or "No words completed",
                "witness": witness, "note": note}

    try:
        import numpy as np

        # Ascending lengths, starting with the suggested 19 and 20. The
        # uint32 cap and 128-row batches bound each array by O(128*C(32,3)).
        while n <= 32:
            check_time()
            alt = ("01" * n)[:n]
            alt_value = int(alt, 2)
            target = (n - 2) ** ((n - 2) ** 2)
            if (literal_product(alt, SEARCH_END) != target or
                    literal_product(("10" * n)[:n], SEARCH_END) != target):
                raise ArithmeticError("alternating reference disagrees with the stated formula")

            masks = deletion_masks(np, n)
            # Complementing commutes with each deletion and merely relabels x.
            # Thus each initial-zero word checks itself and its complement.
            limit = 1 << (n - 1)
            while pos < limit:
                check_time()
                for q in batch_products(np, masks, pos, min(pos + 128, limit)):
                    if pos == alt_value:
                        if q != target:
                            raise ArithmeticError("packed alternating tally disagrees with reference")
                    elif q <= target:
                        # Strict uniqueness: equality refutes the claim too.
                        try:
                            witness = verify(n, pos, q)
                        except OutOfTime:
                            return result("error", "Independent verification exceeded its deadline.")
                        pos += 1
                        note = ("Direct deletion confirms a tie with the alternating words."
                                if q == target else
                                "Direct deletion confirms a smaller product than the alternating words.")
                        return result("counterexample", note, witness)
                    pos += 1
                    check_time()
            n, pos = n + 1, 0

        return result("none_found", "The sweep through length 32 found no counterexample.")
    except OutOfTime:
        return result("none_found", "The time budget ended the search without a counterexample.")
    except Exception as exc:
        return result("error", f"The search failed ({type(exc).__name__}: {exc}).")


if __name__ == "__main__":
    print(json.dumps(search()))
```
