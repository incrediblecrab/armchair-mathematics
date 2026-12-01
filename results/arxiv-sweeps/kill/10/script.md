```python
import itertools
import json
import math
import time
from functools import lru_cache


START = time.monotonic()
SEARCH_END = START + 870
VERIFY_END = START + 894


class Deadline(Exception):
    pass


def check_time(end):
    if time.monotonic() >= end:
        raise Deadline


def strand_cases(end):
    # Small stride d gives a cheap family: each residue modulo d is a chain.
    # Give each chain its own rank interval, trying both orientations. Varying
    # the length of a middle chain can affect when two blocks interact.
    for d in range(1, 5):
        for k in (13, 14):
            strands = [tuple(range(r, k, d)) for r in range(d)]
            for order in itertools.permutations(range(d)):
                for flips in itertools.product((0, 1), repeat=d):
                    check_time(end)
                    p = [0] * k
                    value = 1
                    for r, flip in zip(order, flips):
                        for i in (strands[r][::-1] if flip else strands[r]):
                            p[i] = value
                            value += 1
                    yield tuple(p), k - d


def profile_cases(end):
    # Exhaustive fallback up to equivalence of the glued block orders.
    # If A and B are the prefix and suffix rank sets, shifting a position
    # by d maps sorted(A) to sorted(B) entrywise. Its paths are precisely
    # the strands. Assigning equal-length paths to different residues does
    # not change any gluing: adjacent blocks still identify B[i] with A[i].
    shapes = sorted(
        (math.comb(k, d) ** 2, d, k)
        for k in range(2, 15) for d in range(1, k)
    )
    for _, d, k in shapes:
        ranks = range(1, k + 1)
        sets = list(itertools.combinations(ranks, k - d))
        for a in sets:
            for b in sets:
                check_time(end)
                if any(x == y for x, y in zip(a, b)):
                    continue
                shift = dict(zip(a, b))
                paths = {}
                for x in ranks:
                    if x in b:
                        continue
                    path = [x]
                    while path[-1] in shift:
                        path.append(shift[path[-1]])
                    paths.setdefault(len(path), []).append(path)

                p = [0] * k
                for r in range(d):
                    length = 1 + (k - 1 - r) // d
                    if not paths.get(length):
                        break
                    p[r::d] = paths[length].pop()
                else:
                    yield tuple(p), k - d


def packing_count(p, m, j, end):
    check_time(end)
    if j == 1:
        return 1
    k = len(p)
    d = k - m
    n = k + (j - 1) * d
    order = sorted(range(k), key=p.__getitem__)
    edges = tuple(zip(order, order[1:]))
    pred = [0] * n
    for start in range(0, n - k + 1, d):
        for lo, hi in edges:
            pred[start + hi] |= 1 << (start + lo)
    moves = tuple((1 << i, need) for i, need in enumerate(pred))

    # Removing positions in order of increasing assigned value is a
    # bijection between linear extensions and the permutations counted.
    @lru_cache(maxsize=65536)
    def extensions(left):
        check_time(end)
        if not left:
            return 1
        total = 0
        for bit, need in moves:
            if left & bit and not (left & need):
                total += extensions(left ^ bit)
        return total

    try:
        return extensions((1 << n) - 1)
    finally:
        extensions.cache_clear()


def insertion_count(p, m, j, end):
    # Independent verifier: build the permutation in *position* order.
    # Inserting rank r at the right shifts every existing rank >= r up one.
    # Test every required within-window comparison to the new entry.
    k = len(p)
    d = k - m
    n = k + (j - 1) * d
    starts = range(0, n - k + 1, d)
    # The first block must be p. Only the last k-1 absolute ranks can
    # participate in a future comparison; retain prefix multiplicities.
    states = {tuple(x - 1 for x in p[1:]): 1}
    for pos in range(k, n):
        lower, upper = set(), set()
        for start in starts:
            h = pos - start
            if 0 <= h < k:
                for i in range(h):
                    (lower if p[i] < p[h] else upper).add(i - h)

        new = {}
        for tail, multiplicity in states.items():
            check_time(end)
            lo = max((tail[i] + 1 for i in lower), default=0)
            hi = min((tail[i] for i in upper), default=pos)
            for r in range(lo, hi + 1):
                key = tuple(x + (x >= r) for x in tail[1:]) + (r,)
                new[key] = new.get(key, 0) + multiplicity
        states = new
    return sum(states.values())


def verify_vector(p, m, last):
    k = len(p)
    d = k - m
    if sorted(p) != list(range(1, k + 1)) or not 1 <= m < k:
        raise ValueError("invalid witness permutation or overlap")
    if any((p[a] < p[b]) != (p[d + a] < p[d + b])
           for a in range(m) for b in range(a)):
        raise ValueError("witness does not have the claimed overlap")
    return tuple(insertion_count(p, m, j, VERIFY_END)
                 for j in range(1, last + 1))


def run():
    done = [0, 0]
    representatives = {}
    verifying = False

    def result(status, note, witness=None):
        checked = (
            f"First {done[0]} strand cases: stride d=1..4, then K=(13,14) "
            "within each d, then lexicographic permutations of residues "
            "0..d-1 in increasing rank-interval order, then lexicographic "
            "orientation bits in that order (0=increasing); m=K-d. "
        )
        if done[1]:
            checked += (
                f"Then the first {done[1]} realizable profile_cases representatives "
                "for 2<=K<=14, ordered by (binom(K,d)^2,d,K), then by "
                "lexicographic prefix and suffix rank sets. "
            )
        checked += (
            "All completed cases pooled at j=1..5; each repeated vector compared "
            "to its first representative at j=6..10 or through the first "
            "inequality. Unfinished cases excluded."
        )
        return dict(status=status, checked=checked, witness=witness, note=note)

    try:
        for phase, generate in enumerate((strand_cases, profile_cases)):
            for p, m in generate(SEARCH_END):
                prefix = tuple(packing_count(p, m, j, SEARCH_END)
                               for j in range(1, 6))
                if prefix not in representatives:
                    representatives[prefix] = (p, m, [])
                else:
                    q, overlap, ref_tail = representatives[prefix]
                    tail = []
                    for j in range(6, 11):
                        if len(ref_tail) == j - 6:
                            ref_tail.append(packing_count(q, overlap, j, SEARCH_END))
                        tail.append(packing_count(p, m, j, SEARCH_END))
                        if ref_tail[j - 6] == tail[-1]:
                            continue

                        verifying = True
                        a = verify_vector(q, overlap, j)
                        b = verify_vector(p, m, j)
                        if (a != prefix + tuple(ref_tail[:j - 5])
                                or b != prefix + tuple(tail)
                                or a[:-1] != b[:-1] or a[-1] == b[-1]):
                            raise ArithmeticError("independent counts disagree")
                        done[phase] += 1
                        return result(
                            "counterexample",
                            "Independent rank insertion verified every displayed count.",
                            {"first_different_j": j,
                             "pairs": [{"pi": q, "m": overlap, "counts": a},
                                       {"pi": p, "m": m, "counts": b}]},
                        )
                done[phase] += 1
        return result("none_found", "No tested collision differed through ten occurrences.")
    except Deadline:
        if verifying:
            return result("error", "Independent verification did not finish before the deadline.")
        return result("none_found", "The search reached its wall-time budget.")
    except Exception as exc:
        return result("error", f"{type(exc).__name__}: {exc}.")


if __name__ == "__main__":
    print(json.dumps(run(), separators=(",", ":")))
```
