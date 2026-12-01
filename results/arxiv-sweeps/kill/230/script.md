```python
import time

START = time.monotonic()
SEARCH_END = START + 850
VERIFY_END = START + 890

import json
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, permutations
from math import comb


class Deadline(Exception):
    pass


def check(end=SEARCH_END):
    if time.monotonic() >= end:
        raise Deadline


# Unlabeled poset counts, used for scheduling and checking completed batches,
# not for generating posets or deciding the inequality.
POSET_COUNTS = (
    1, 1, 2, 5, 16, 63, 318, 2045, 16999, 183231,
    2567284, 46749427, 1104891746,
)


def canonical(d):
    """Is d the lexicographically least code over all linear extensions?"""
    check()
    m = len(d)
    up = tuple(sum(1 << w for w in range(m) if d[w] & (1 << v))
               for v in range(m))

    # Input masks are sorted. If all ties are interchangeable twins, the
    # given order already makes the least available choice at every step.
    if all(d[i] != d[i - 1] or up[i] == up[i - 1] for i in range(1, m)):
        return True

    older_twins = []
    groups = {}
    for v in range(m):
        key = (d[v], up[v])
        older_twins.append(groups.get(key, 0))
        groups[key] = older_twins[-1] | (1 << v)

    def visit(left, i, renamed):
        check()
        choices = left
        while choices:
            check()
            bit = choices & -choices
            choices ^= bit
            v = bit.bit_length() - 1
            if left & (d[v] | older_twins[v]):
                continue
            if renamed[v] < d[i]:
                return False  # This smaller prefix has a linear extension.
            if renamed[v] == d[i]:
                new = tuple(x | (1 << i) if p & bit else x
                            for x, p in zip(renamed, d))
                if not visit(left ^ bit, i + 1, new):
                    return False
        return True

    return visit((1 << m) - 1, 0, (0,) * m)


def posets(m, d=()):
    check()
    if len(d) == m:
        yield d
        return
    # In a least code, masks are nondecreasing: a newly available vertex
    # needs the newest (highest) bit. Every prefix must itself be canonical,
    # since a better ordering of that ideal could keep the original suffix.
    for p in range(d[-1] if d else 0, 1 << len(d)):
        check()
        if any((p & (1 << v)) and (dv & ~p) for v, dv in enumerate(d)):
            continue  # The proposed strict predecessor set is not an ideal.
        child = d + (p,)
        if canonical(child):
            yield from posets(m, child)


def sizes(n, m):
    for cuts in combinations(range(1, n), m - 1):
        check()
        ends = (0,) + cuts + (n,)
        yield tuple(ends[i + 1] - ends[i] for i in range(m))


def augment(i, rows, target, owner, seen):
    choices = rows[i] & target
    while choices:
        check()
        bit = choices & -choices
        choices ^= bit
        if bit in seen:
            continue
        seen.add(bit)
        if bit not in owner or augment(owner[bit], rows, target, owner, seen):
            owner[bit] = i
            return True
    return False


@lru_cache(maxsize=16384)
def target_count(rows):
    """Number of distinct target sets saturating these sorted source rows."""
    check()
    j = len(rows)
    if rows[0] == 0:
        return 0
    if rows[0] == rows[-1]:
        return comb(rows[0].bit_count(), j)
    union = 0
    for r in rows:
        union |= r
    if union.bit_count() < j:
        return 0
    if j == 2:
        # Within the union, a two-set works iff it meets both rows.
        a, b = rows
        return (comb(union.bit_count(), 2) - comb((a & ~b).bit_count(), 2)
                - comb((b & ~a).bit_count(), 2))
    for i, r in enumerate(rows):
        if not (r & (r - 1)):
            # Every matching must assign this particular target to row i.
            return target_count(tuple(sorted(x & ~r for h, x in enumerate(rows)
                                             if h != i)))

    bits = tuple(1 << t for t in range(union.bit_length()) if union & (1 << t))
    count = 0
    for chosen in combinations(bits, j):
        check()
        target = sum(chosen)
        owner = {}
        if all(augment(i, rows, target, owner, set()) for i in range(j)):
            count += 1
    return count


def coefficients(d, a):
    # Strict reading: equivalent distinct elements are allowed; S and T are
    # ordered, disjoint, labeled sets, not orbits and not individual matchings.
    q = sum(a) // 2
    g = [1] + [0] * q
    shifts = []
    blocks = []
    offset = 0
    for h in a:
        shifts.append(offset)
        blocks.append(((1 << h) - 1) << offset)
        offset += h
    reach = tuple(sum(blocks[t] for t in range(len(a))
                      if s == t or d[t] & (1 << s)) for s in range(len(a)))

    def sources(start, src, rows, weight):
        check()
        j = len(rows)
        if j:
            count = target_count(tuple(sorted(r & ~src for r in rows)))
            if not count:
                # Any matching for an extension would restrict to one here.
                return
            g[j] += weight * count
        if j == q:
            return
        for c in range(start, len(a)):
            check()
            for h in range(1, min(a[c], q - j) + 1):
                check()
                # Fix a representative S in each class, restoring all labeled
                # choices by its binomial weight. Targets remain labeled.
                bits = ((1 << h) - 1) << shifts[c]
                sources(c + 1, src | bits, rows + (reach[c],) * h,
                        weight * comb(a[c], h))

    sources(0, 0, (), 1)
    return g


def make_witness(d, a, k, g):
    cls = [c for c, h in enumerate(a) for _ in range(h)]
    edges = [[u, v] for u, s in enumerate(cls, 1) for v, t in enumerate(cls, 1)
             if s == t or d[t] & (1 << s)]
    return {"n": len(cls), "leq": edges, "k": k, "gamma": g}


def verify(w):
    # Independent definition-level check on the explicit 1-based relation.
    # No quotient, counting shortcuts, matching routine or search cache.
    n, k = w["n"], w["k"]
    q = n // 2
    if n < 1 or not 1 <= k < q:
        raise ValueError("candidate outside the conjecture domain")
    vertices = range(n)
    rel = [[False] * n for _ in vertices]
    for u, v in w["leq"]:
        check(VERIFY_END)
        if not (1 <= u <= n and 1 <= v <= n):
            raise ValueError("edge outside the ground set")
        rel[u - 1][v - 1] = True
    for u in vertices:
        check(VERIFY_END)
        if not rel[u][u]:
            raise ValueError("relation is not reflexive")
        for v in vertices:
            if rel[u][v] and any(rel[v][z] and not rel[u][z] for z in vertices):
                raise ValueError("relation is not transitive")

    g = []
    for j in range(q + 1):
        check(VERIFY_END)
        count = 0
        for s in combinations(vertices, j):
            check(VERIFY_END)
            outside = tuple(v for v in vertices if v not in s)
            for t in combinations(outside, j):
                check(VERIFY_END)
                for image in permutations(t):
                    check(VERIFY_END)
                    if all(rel[u][v] for u, v in zip(s, image)):
                        count += 1
                        break
        g.append(count)
    if g != w["gamma"] or g[0] != 1:
        raise ValueError("independent coefficient counts disagree")
    b = [Fraction(x, comb(q, j)) for j, x in enumerate(g)]
    if not b[k] ** 2 < b[k - 1] * b[k + 1]:
        raise ValueError("independent normalized comparison is not a violation")


def jobs():
    # No prior exhaustive range is specified. Include n=9..12 beyond the
    # explicit n=8 example, interleaving cheap batches with those for n=4..8.
    work = []
    for n in range(4, len(POSET_COUNTS)):
        check()
        pairs = sum(comb(n, j) * comb(n - j, j) for j in range(n // 2 + 1))
        for m in range(1, n + 1):
            cases = POSET_COUNTS[m] * comb(n - 1, m - 1)
            work.append((cases * pairs, n, m))
    return sorted(work)


def main():
    done = {}
    active = None
    count = 0
    verifying = False

    def result(status, witness, note):
        parts = ["n=1..3 vacuous (no k)"]
        for n in sorted(done):
            ms = ",".join(map(str, sorted(done[n])))
            parts.append(f"n={n}: all preorders up to relabeling with m in {{{ms}}}")
        if active is not None:
            n, m = active
            parts.append(f"n={n}, m={m}: first {count} (d,a) in lexicographic order")
        parts.append("m counts equivalence classes; d is the least tuple of strict "
                     "predecessor masks over linear extensions (first vertex is bit 0), "
                     "and a ranges over ordered positive class sizes summing to n")
        return {"status": status, "checked": "; ".join(parts),
                "witness": witness, "note": note}

    try:
        for _, n, m in jobs():
            active, count = (n, m), 0
            check()
            q = n // 2
            for d in posets(m):
                check()
                for a in sizes(n, m):
                    check()
                    g = coefficients(d, a)
                    for k in range(1, q):
                        delta = (k * (q - k) * g[k] ** 2
                                 - (k + 1) * (q - k + 1) * g[k - 1] * g[k + 1])
                        if delta < 0:
                            verifying = True
                            w = make_witness(d, a, k, g)
                            verify(w)
                            count += 1
                            return result("counterexample", w,
                                          "Direct bijection enumeration confirms the strict violation.")
                    count += 1
            if count != POSET_COUNTS[m] * comb(n - 1, m - 1):
                raise ArithmeticError("completed batch has an unexpected case count")
            done.setdefault(n, []).append(m)
            active = None
        return result("none_found", None, "All scheduled exact comparisons were nonnegative.")
    except Deadline:
        if verifying:
            return result("error", None, "The candidate could not be verified before the deadline.")
        return result("none_found", None, "No violation was found before the search deadline.")
    except Exception as exc:
        return result("error", None, f"Computation failed with {type(exc).__name__}: {exc}.")


if __name__ == "__main__":
    print(json.dumps(main(), separators=(",", ":")))
```
