```python
import sys
import time

START = time.monotonic()
sys.dont_write_bytecode = True

import json
from itertools import combinations, islice, permutations
from math import comb, factorial

KS = range(3, 6)
NS = range(12, 25)
SEARCH_END = START + 640
VERIFY_END = START + 880


class Deadline(Exception):
    pass


def check_time(deadline):
    if time.monotonic() >= deadline:
        raise Deadline


def first_hit_counts(np, a, b, target):
    # Strict reading: every earlier start is forbidden, including starts
    # whose windows overlap the final window. Equality refutes the claim.
    k = len(a)
    d = k - 1
    specs = []
    for p in (a, b):
        tail = p[1:]
        ordered = sorted(tail)
        ranks = tuple(ordered.index(x) for x in tail)
        later_smaller = tuple(sum(y < x for y in tail[j + 1:])
                              for j, x in enumerate(tail))
        specs.append((p[0] - 1, ranks, later_smaller))

    # An insertion rank is zero-based at the time of insertion. A sequence
    # of insertion ranks specifies exactly one permutation. Keep the last d
    # insertion ranks: appending a rank just drops the oldest coordinate.
    # At length d no window exists yet, and every history has weight one.
    # All tensors have at most four axes and at most 24**4 entries.
    state = np.empty(tuple(range(1, k)), dtype=object)
    state.fill(1)  # Python integers, including in all subsequent sums.
    hits = [0, 0]

    for m in range(k, target + 1):
        check_time(SEARCH_END)
        pref = np.empty((state.shape[0] + 1,) + state.shape[1:], dtype=object)
        pref[0] = 0
        np.cumsum(state, axis=0, dtype=object, out=pref[1:])

        # Initially allow every appended rank; then subtract first hits.
        nxt = None
        if m < target:
            nxt = np.repeat(pref[-1, ..., None], m, axis=-1)

        choices = combinations(range(m), d)
        while True:
            check_time(SEARCH_END)
            batch = tuple(islice(choices, 1024))
            if not batch:
                break
            z = np.asarray(batch, dtype=np.intp).T
            for label, (gap, ranks, later_smaller) in enumerate(specs):
                # Each column of z lists the sorted absolute ranks of the
                # final d entries. The pattern fixes their order. Deleting
                # later entries converts absolute ranks to insertion ranks.
                code = tuple(z[r] - s for r, s in zip(ranks, later_smaller))

                # The oldest window entry must lie in gap number 'gap'.
                # Deleting the tail removes exactly 'gap' smaller ranks.
                # Its possible insertion ranks therefore form [lo, hi).
                lo = z[gap - 1] + 1 - gap if gap else 0
                hi = (z[gap] if gap < d else m) - gap
                kept = code[:-1]
                delta = pref[(hi,) + kept] - pref[(lo,) + kept]
                if nxt is None:
                    hits[label] += int(delta.sum())
                else:
                    # For a fixed tail order, distinct rank sets give
                    # distinct codes, so indexed subtraction loses no hits.
                    nxt[code] -= delta
        if nxt is not None:
            state = nxt

    return tuple(hits)


def direct_counts(a, b, n):
    # Independent construction from the definition: fix the final pattern
    # and prepend actual ranks. Only the new leading window needs testing.
    k = len(a)
    if not (3 <= k < n and tuple(sorted(a)) == tuple(range(1, k + 1))
            and b == a[-1:] + a[:-1]):
        raise ValueError("candidate outside the conjecture domain")

    whole = range(k)
    tail = range(k - 1)
    forbidden = {tuple(sorted(whole, key=p.__getitem__)) for p in (a, b)}
    tail_orders = {tuple(sorted(tail, key=p[1:].__getitem__)) for p in (a, b)}

    def count(end):
        # Keys are the first k-1 absolute ranks in the current permutation.
        # Equal keys admit identical prepends, so their weights can be added.
        states = {end[:-1]: 1}
        total = 0
        for m in range(k, n):
            check_time(VERIFY_END)
            new = {}
            last = m + 1 == n
            for front, ways in states.items():
                check_time(VERIFY_END)
                possible = tuple(sorted(tail, key=front.__getitem__)) in tail_orders
                if last and not possible:
                    total += (m + 1) * ways
                    continue
                for r in range(1, m + 2):  # At most 24 ranks.
                    w = (r,) + tuple(x + (x >= r) for x in front)
                    if possible and tuple(sorted(whole, key=w.__getitem__)) in forbidden:
                        continue
                    if last:
                        total += ways
                    else:
                        key = w[:-1]
                        new[key] = new.get(key, 0) + ways
            states = new
        return total

    return count(a), count(b)


def describe(done):
    parts = []
    for k in KS:
        size = factorial(k)
        full = [n for n in NS if done.get((k, n)) == size]
        if full:
            # The scheduling cost is strictly increasing in n for fixed k.
            parts.append(f"k={k}, all A in S_{k}, {full[0]}<=n<={full[-1]}")
        for n in NS:
            c = done.get((k, n), 0)
            if 0 < c < size:
                parts.append(f"k={k}, n={n}, first {c} A in lexicographic order")
    return "; ".join(parts) or "No completed cases"


def run():
    done = {}
    pending = None

    def result(status, note, witness=None):
        return {"status": status, "checked": describe(done),
                "witness": witness, "note": note}

    try:
        import numpy as np

        # Exact number of predecessor tensor entries scanned per case,
        # summed over its layers. Recompute layers rather than caching a
        # tensor for every pattern; only the 39 block descriptors are sorted.
        jobs = sorted((factorial(k - 1) * comb(n, k), k, n)
                      for k in KS for n in NS)
        for _, k, n in jobs:
            check_time(SEARCH_END)
            for i, a in enumerate(permutations(range(1, k + 1)), 1):
                check_time(SEARCH_END)
                b = a[-1:] + a[:-1]
                ca, cb = first_hit_counts(np, a, b, n)
                if cb <= ca:
                    pending = f"k={k}, n={n}, A={a}"
                    va, vb = direct_counts(a, b, n)
                    if (va, vb) != (ca, cb):
                        return result("error", f"At {pending} the forward counts "
                                      f"{(ca, cb)} disagree with direct counts {(va, vb)}.")
                    done[k, n] = i
                    return result("counterexample",
                                  "Independent prepending counts confirm the failure of strict inequality.",
                                  {"k": k, "A": list(a), "B": list(b),
                                   "n": n, "a_n": va, "b_n": vb})
                done[k, n] = i

        return result("none_found", "The strict inequality held throughout the checked range.")
    except Deadline:
        if pending is not None:
            return result("error", f"Direct verification reached its time cutoff at {pending}.")
        return result("none_found", "The search reached its time cutoff without finding a violation.")
    except ImportError:
        return result("error", "NumPy could not be loaded for the exact transfer calculation.")
    except (ArithmeticError, IndexError, MemoryError, TypeError, ValueError) as exc:
        return result("error", f"The computation stopped with {type(exc).__name__}: {exc}.")


if __name__ == "__main__":
    print(json.dumps(run(), separators=(",", ":")), flush=True)
```
