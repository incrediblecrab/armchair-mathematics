```python
from time import monotonic

START = monotonic()

import json
from bisect import bisect_right
from functools import lru_cache
from heapq import nsmallest
from itertools import combinations, permutations

K_MAX = 12
H_MAX = 13
IDEAL_LIMIT = 1 << 20
BATCH = 128
deadline = START + 775  # Reserve time for independent verification.


class TimeUp(Exception):
    pass


def tick():
    if monotonic() >= deadline:
        raise TimeUp


# The paper gives no numerical cutoff, so novelty relative to its unpublished
# tests cannot be certified. Skip the two proved families and search beyond
# both K=10 and moment index 9.
#
# Since 2m <= K, only consecutive blocks overlap. The j-th smallest suffix
# entry of a block is identified with the j-th smallest prefix entry of the
# next block, by the equal-relative-order hypothesis. Thus the glued chains
# depend only on the two sorted rank sets, not on their common positional
# order or the ordering of the middle entries. Use one actual permutation
# per class. Reversing positions AND complementing values preserves counts.
def representative(k, inner):
    ends = (1,) + inner + (k,)
    middle = tuple(x for x in range(1, k + 1) if x not in ends)
    return ends[::2] + middle + ends[1::2]


def job_keys():
    for k in range(6, K_MAX + 1):
        for m in range(3, k // 2 + 1):
            tick()
            if (k, m) == (6, 3):
                continue
            for inner in combinations(range(2, k), 2 * m - 2):
                tick()
                if inner > tuple(k + 1 - x for x in reversed(inner)):
                    continue
                ends = (1,) + inner + (k,)
                p, s = ends[::2], ends[1::2]

                # An ideal cuts each block chain after q ranks. Adjacent cuts
                # agree precisely when the old suffix count equals the new
                # prefix count. Hence J counts ideals, not linear extensions.
                cuts = [(bisect_right(p, q), bisect_right(s, q))
                        for q in range(k + 1)]
                ways = [1] * (m + 1)  # No incoming restriction on block zero.
                for h in range(H_MAX + 1):
                    tick()
                    new = [0] * (m + 1)
                    for incoming, outgoing in cuts:
                        new[outgoing] += ways[incoming]
                    ways = new
                    j = sum(ways)
                    if j > IDEAL_LIMIT:
                        break  # Every consistent cut tuple admits a next cut.
                    if h >= 2:
                        yield j, k, m, inner, h


def ordered_jobs():
    # Order by the exact state count of the largest moment. Re-scan the
    # generator instead of storing a catalogue or a heap entry per pattern.
    cursor = None
    while True:
        tick()
        batch = nsmallest(BATCH, (key for key in job_keys()
                                  if cursor is None or key > cursor))
        if not batch:
            return
        for key in batch:
            tick()
            yield key
        cursor = batch[-1]


@lru_cache(maxsize=4096)
def moment(pi, m, r):
    k = len(pi)
    step = k - m
    n = k + r * step
    order = sorted(range(k), key=pi.__getitem__)

    # Strict reading: impose every prescribed block chain, and impose NO
    # condition at other starts. Adjacent rank comparisons imply the full
    # chain. Group equal edge displacements for bit-parallel readiness tests.
    sources = {}
    for t in range(r + 1):
        tick()
        for a, b in zip(order, order[1:]):
            d = b - a
            sources[d] = sources.get(d, 0) | (1 << (t * step + a))
    up = [(d, mask) for d, mask in sources.items() if d > 0]
    down = [(-d, mask) for d, mask in sources.items() if d < 0]

    # Keys are complements of ideals. Assign the values 1,...,n in order.
    layer = {(1 << n) - 1: 1}
    visited = 0
    for _ in range(n):
        tick()
        visited += len(layer)
        nxt = {}
        for left, count in layer.items():
            tick()
            blocked = 0
            for d, mask in up:
                blocked |= (left & mask) << d
            for d, mask in down:
                blocked |= (left & mask) >> d
            ready = left & ~blocked
            while ready:
                tick()
                bit = ready & -ready
                ready ^= bit
                child = left ^ bit
                nxt[child] = nxt.get(child, 0) + count
            if visited + len(nxt) > IDEAL_LIMIT:
                raise ArithmeticError("ideal budget disagrees with cut count")
        layer = nxt
    return layer[0], visited + len(layer)


def negative_minor(values, h):
    # A representing measure requires both Hankel forms to be PSD:
    # their quadratic forms integrate x^s f(x)^2 for s=0,1.
    s = h % 2
    n = h // 2 + 1
    a = [[values[i + j + s] for j in range(n)] for i in range(n)]
    kept = ()
    den = 1
    for k in range(n):
        tick()
        # The active matrix is den times the Schur complement of kept,
        # where den is its positive principal determinant (initially 1).
        pivot = a[k][k]
        if pivot < 0:
            return kept + (k,), pivot
        if pivot == 0:
            for j in range(k + 1, n):
                if a[k][j]:
                    return kept + (k, j), -(a[k][j] ** 2 // den)
            continue  # A zero residual row and column do not affect PSD.
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                a[i][j] = (pivot * a[i][j] - a[i][k] * a[k][j]) // den
        kept += (k,)
        den = pivot
    return None


def direct_moment(pi, m, r):
    # Independent verifier: assign values from largest to smallest, using
    # actual positions and pattern ranks, not the search's edges or bitsets.
    k = len(pi)
    blocks = r + 1
    n = k + r * (k - m)
    position = [[0] * (k + 1) for _ in range(blocks)]
    owners = [[] for _ in range(n)]
    for t in range(blocks):
        tick()
        for offset, rank in enumerate(pi):
            x = t * (k - m) + offset
            position[t][rank] = x
            owners[x].append((t, rank))

    @lru_cache(maxsize=IDEAL_LIMIT)
    def descend(heights):
        tick()
        if not any(heights):
            return 1
        total = 0
        for t, height in enumerate(heights):
            tick()
            if not height:
                continue
            shared = owners[position[t][height]]
            # The next largest value can go here iff the position is the
            # largest remaining rank in EVERY block containing it.
            if shared[0][0] != t or any(heights[u] != q for u, q in shared):
                continue
            child = list(heights)
            for u, _ in shared:
                child[u] -= 1
            total += descend(tuple(child))
        return total

    try:
        return descend((k,) * blocks)
    finally:
        descend.cache_clear()


def verify(pi, m, s, indices, claimed, values):
    k = len(pi)
    if not 2 <= m <= k // 2 or sorted(pi) != list(range(1, k + 1)):
        raise ValueError("invalid permutation or overlap length")
    front, back = pi[:m], pi[-m:]
    p, z = sorted(front), sorted(back)
    if (p[0] != 1 or z[-1] != k
            or any(p[i] >= z[i] for i in range(m))
            or any(z[i] >= p[i + 1] for i in range(m - 1))):
        raise ValueError("invalid alternating endpoints")
    for i in range(m):
        for j in range(i):
            if (front[i] < front[j]) != (back[i] < back[j]):
                raise ValueError("overlap order mismatch")
    if (s not in (0, 1) or not indices or indices[0] < 0
            or indices != tuple(sorted(set(indices)))
            or 2 * indices[-1] + s >= len(values)):
        raise ValueError("invalid principal index set or shift")

    exact = {}
    for i in indices:
        for j in indices:
            tick()
            h = i + j + s
            if h not in exact:
                exact[h] = direct_moment(pi, m, h)
                if exact[h] != values[h]:
                    raise ArithmeticError("independent block count disagrees")

    # Independent signed Leibniz determinant, streaming at most 7! terms.
    det = 0
    for perm in permutations(range(len(indices))):
        tick()
        term = 1
        for i, col in enumerate(perm):
            term *= exact[indices[i] + indices[col] + s]
            if sum(c > col for c in perm[:i]) % 2:
                term = -term
        det += term
    if det >= 0 or det != claimed:
        raise ArithmeticError("negative determinant did not verify")


def coverage(count, last):
    if last is None:
        return "0 completed Hankel PSD decisions."
    return (
        f"{count} completed PSD decisions: lexicographic prefix through "
        f"(J,K,m,U,h)={last!r} inclusive; 6<=K<={K_MAX}, 3<=m<=K//2, "
        "excluding (K,m)=(6,3); U is an increasing (2m-2)-subset of "
        "2..K-1 with U<=reverse_complement(U) lexicographically, where "
        "reverse_complement reverses U and replaces x by K+1-x; the "
        "alternating sorted prefix/suffix ranks are taken from (1,*U,K), "
        "representing all compatible orders and their reverse complements; "
        f"2<=h<={H_MAX}, J<= {IDEAL_LIMIT} is the number of ideals of the "
        "h+1 prescribed block chains glued at their shared positions; each "
        "decision tests (A[i+j+(h mod 2)]) for 0<=i,j<=floor(h/2)."
    )


def main():
    global deadline
    count, last = 0, None
    verifying = False

    def result(status, note, witness=None):
        return {"status": status, "checked": coverage(count, last),
                "witness": witness, "note": note}

    try:
        for key in ordered_jobs():
            tick()
            j, k, m, inner, h = key
            pi = representative(k, inner)
            entries = [moment(pi, m, r) for r in range(h + 1)]
            if entries[-1][1] != j:
                raise ArithmeticError("independent ideal counts disagree")
            values = [value for value, _ in entries]
            bad = negative_minor(values, h)
            if bad is not None:
                verifying = True
                deadline = START + 880
                indices, det = bad
                s = h % 2
                verify(pi, m, s, indices, det, values)
                count, last = count + 1, key
                witness = {"K": k, "pi": list(pi), "m": m, "s": s,
                           "indices": list(indices), "determinant": det}
                return result("counterexample",
                              "The independently verified negative principal "
                              "minor rules out a representing measure.", witness)
            count, last = count + 1, key
    except TimeUp:
        if verifying:
            return result("error", "Independent verification timed out, so "
                          "no counterexample is reported.")
        return result("none_found", "No completed test found a negative "
                      "principal minor before the search deadline.")
    except Exception as exc:
        return result("error", f"Computation failed ({type(exc).__name__}: {exc}).")
    return result("none_found", "All matrices in the indicated finite search "
                  "were positive semidefinite, which does not prove the conjecture.")


if __name__ == "__main__":
    print(json.dumps(main(), separators=(",", ":")))
```
