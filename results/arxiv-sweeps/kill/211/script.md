```python
import time

START = time.monotonic()
SEARCH_END = START + 850
VERIFY_END = START + 880

import json
from functools import lru_cache
from itertools import permutations


class TimeLimit(Exception):
    pass


def tick(end=SEARCH_END):
    if time.monotonic() >= end:
        raise TimeLimit


def words(k, prefix=(0,)):
    """Restricted-growth words: endpoint labels in first-occurrence order."""
    if len(prefix) == k:
        yield prefix
        return
    for x in range(max(prefix) + 2):
        yield from words(k, prefix + (x,))


def relabel(word, order):
    labels = {}
    return tuple(labels.setdefault(word[i], len(labels)) for i in order)


def patterns(k):
    for left in words(k):
        for right in words(k):
            tick()
            if len(set(zip(left, right))) != k:
                continue
            # Stream edge orderings; keep the least encoding of each pattern.
            for order in permutations(range(k)):
                if (relabel(left, order), relabel(right, order)) < (left, right):
                    break
            else:
                yield left, right


def cases():
    # Fewer bridges first, then smaller unreported vertex counts.
    for k in range(1, 5):
        for n in range(11, 101):
            tick()
            for left, right in patterns(k):
                lo = max(3, n - 50, 1 + max(left))
                hi = min(n // 2, n - 1 - max(right))
                for a in range(lo, hi + 1):
                    tick()
                    yield k, n, left, right, a


def charpoly(matrix):
    """Integer Faddeev-LeVerrier recurrence; dimension at most ten."""
    d = len(matrix)
    b = [[int(i == j) for j in range(d)] for i in range(d)]
    coeff = [1]
    for r in range(1, d + 1):
        tick()
        b = [[sum(x * row[j] for x, row in zip(mrow, b))
              for j in range(d)] for mrow in matrix]
        c, rem = divmod(-sum(b[i][i] for i in range(d)), r)
        if rem:
            raise ArithmeticError("nonintegral characteristic coefficient")
        coeff.append(c)
        for i in range(d):
            b[i][i] += c
    return coeff


@lru_cache(maxsize=64)
def basis(left, right):
    p, s = 1 + max(left), 1 + max(right)
    off = p + 1

    def sample(x, y):
        # Quotient of A+I: singleton bridge endpoints and one bulk per side.
        # An empty bulk gives a zero column, adding only a zero eigenvalue.
        sizes = [1] * p + [x] + [1] * s + [y]
        d = len(sizes)
        mat = [[sizes[j] if (i < off) == (j < off) else 0
                for j in range(d)] for i in range(d)]
        for i, j in zip(left, right):
            mat[i][off + j] = mat[off + j][i] = 1
        return charpoly(mat)

    # Each bulk size occurs in only one column, so the determinant is affine
    # in each size separately. Directions omitted within a bulk have root zero.
    return tuple((z, l - z, r - z, both - l - r + z)
                 for z, l, r, both in zip(sample(0, 0), sample(1, 0),
                                          sample(0, 1), sample(1, 1)))


def above(poly, p, q):
    """Number of roots strictly above p/q, counting multiplicity."""
    # Coefficients of q^d P((X+p)/q), by Horner. All roots are real, so
    # Descartes' sign variations count positive roots exactly, ignoring zeros.
    shifted = [1]
    scale = 1
    for c in poly[1:]:
        scale *= q
        shifted.append(0)
        for j in range(len(shifted) - 1, 0, -1):
            shifted[j] += p * shifted[j - 1]
        shifted[-1] += c * scale
    positive, changes = True, 0
    for c in shifted[1:]:
        if c:
            changes += (c > 0) != positive
            positive = c > 0
    return changes


def halve(poly, rank, lo, hi, new_den):
    mid = lo + hi
    if above(poly, mid, new_den) >= rank:
        return mid, 2 * hi
    return 2 * lo, mid


def decide(a, b, left, right):
    x, y = a - 1 - max(left), b - 1 - max(right)
    poly = [z + l*x + r*y + lr*x*y for z, l, r, lr in basis(left, right)]
    while poly[-1] == 0:
        poly.pop()
    twice_m = a*(a - 1) + b*(b - 1) + 2*len(left)

    # mu_i = lambda_i + 1. Without bridges the top roots are b,a.
    # The bridge perturbation has norm ||E||_2 <= ||E||_F = sqrt(k) <= 2,
    # where E is the rectangular cross-edge matrix. Thus mu_3 <= 2.
    # Retaining the whole left clique and the unmarked right vertices gives
    # mu_2 >= min(a,y) by interlacing. Here max(a-2,min(a,y)) >= 3:
    # if a <= 4 then b >= 7 and y >= b-4. Both wanted roots survive compression.
    l1, h1 = b, b + 2
    l2, h2 = max(a - 2, min(a, y)), a + 2
    q, sep_den = 1, None
    while True:
        tick()
        if h2 < l1:
            # Disjoint isolators; the Perron root is simple by connectivity.
            # Strict reading: equality is not a counterexample, and the
            # weaker product inequality imposes no extra condition.
            cut = twice_m * q*q
            upper = (h1 - q)**2 + h2*h2 - cut
            if upper <= 0:
                return None
            if (l1 - q)**2 + l2*l2 > cut:
                return l1 - q, l2 - q, q  # lower bounds for A, not A+I

            # Handle exact equality without assuming bisection separates it.
            # D=(mu_1-1)^2+mu_2^2-2m is an algebraic integer of degree <= d^2.
            # All conjugates of the roots are quotient roots, of modulus <= n.
            # Hence every conjugate of D has modulus < C=4(n+1)^2. A nonzero
            # integer norm then implies |D| >= 1/C^(d^2-1).
            if q.bit_length() > 48:
                if sep_den is None:
                    d = len(poly) - 1
                    sep_den = (4 * (a + b + 1)**2)**(d*d - 1)
                if upper * sep_den < q*q:
                    return None
        q *= 2
        l1, h1 = halve(poly, 1, l1, h1, q)
        l2, h2 = halve(poly, 2, l2, h2, q)


def graph_edges(a, b, left, right):
    edges = []
    for start, stop in ((0, a), (a, a + b)):
        for i in range(start, stop):
            tick(VERIFY_END)
            edges.extend((i, j) for j in range(i + 1, stop))
    edges.extend((i, a + j) for i, j in zip(left, right))
    return edges


def full_count(adj, p, q):
    """Independent inertia count on pI-qA, without graph compression."""
    n = len(adj)
    mat = [[p if i == j else -q * adj[i][j] for j in range(n)]
           for i in range(n)]
    # Noninteger p/q cannot be a root of any monic integer characteristic
    # polynomial, including those of the leading principal submatrices.
    # Bareiss pivots are leading minors; consecutive sign changes count
    # negative LDL^T pivots, hence adjacency eigenvalues strictly above p/q.
    prev, count = 1, 0
    for i in range(n):
        tick(VERIFY_END)
        pivot = mat[i][i]
        if pivot == 0:
            raise ArithmeticError("zero leading minor in verification")
        count += (pivot > 0) != (prev > 0)
        for j in range(i + 1, n):
            f = mat[i][j]
            for k in range(j, n):
                tick(VERIFY_END)
                mat[j][k], rem = divmod(pivot*mat[j][k] - f*mat[i][k], prev)
                if rem:
                    raise ArithmeticError("inexact Bareiss division")
        prev = pivot
    return count


def verify(n, edges, bounds):
    if n < 2:
        raise ValueError("too few vertices")
    adj = [bytearray(n) for _ in range(n)]
    for i, j in edges:
        tick(VERIFY_END)
        if not (0 <= i < n and 0 <= j < n) or i == j or adj[i][j]:
            raise ValueError("invalid simple graph edge")
        adj[i][j] = adj[j][i] = 1
    seen, stack = {0}, [0]
    while stack:
        tick(VERIFY_END)
        for j, linked in enumerate(adj[stack.pop()]):
            if linked and j not in seen:
                seen.add(j)
                stack.append(j)
    if len(seen) != n:
        raise ValueError("disconnected graph")

    twice_m = sum(map(sum, adj))
    u, v, q = bounds
    if min(u, v, q) <= 0 or u*u + (v + q)**2 <= twice_m*q*q:
        raise ArithmeticError("candidate bounds do not certify a violation")

    # Move strictly below both bounds to noninteger rationals, preserving
    # positivity. The full-matrix counts, not the search, must certify them.
    factor = 2
    while True:
        tick(VERIFY_END)
        p, r, den = u*factor - 1, v*factor - 1, q*factor
        if p*p + (r + den)**2 > twice_m*den*den:
            break
        factor *= 2
    if full_count(adj, p, den) < 1 or full_count(adj, r, den) < 2:
        raise ArithmeticError("full adjacency inertia rejected candidate bounds")
    return [[p, den], [r, den]]


def run():
    done, last, witness = 0, None, None
    verifying = False
    status = "none_found"
    note = "The specified two-clique family was exhausted without a strict violation."
    try:
        for k, n, left, right, a in cases():
            bounds = decide(a, n - a, left, right)
            if bounds is not None:
                verifying = True
                edges = graph_edges(a, n - a, left, right)
                lower = verify(n, edges, bounds)
                witness = {"n": n, "edges": edges,
                           "strict_lower_bounds_num_den": lower}
            done += 1
            last = (k, n, left, right, a)
            if witness is not None:
                status = "counterexample"
                note = "Independent full-adjacency inertia counts certify a strict violation."
                break
    except TimeLimit:
        if verifying:
            status = "error"
            note = "The time limit interrupted direct verification of an unreported candidate."
        else:
            note = "The time limit was reached without a verified violation."
    except Exception as exc:
        status, witness = "error", None
        note = f"Computation stopped on {type(exc).__name__}: {exc}."

    checked = (
        f"{done} completed cases in the lexicographic (k,n,L,R,a) prefix: "
        "cliques 3<=a<=b<=50, n=a+b>=11, 1<=k<=4 distinct bridges "
        "(L[i],a+R[i]) with zero-based local labels; (L,R) is least over "
        "edge orders after first-occurrence relabeling on each side; "
        f"last inclusive={json.dumps(last, separators=(',', ':'))}"
    )
    return {"status": status, "checked": checked, "witness": witness, "note": note}


if __name__ == "__main__":
    print(json.dumps(run(), separators=(",", ":")))
```
