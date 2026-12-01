```python
from time import monotonic

START = monotonic()
SEARCH_END = START + 870
VERIFY_END = START + 888

import json
from itertools import combinations, permutations
from math import comb, factorial


class TimeUp(Exception):
    pass


def poll(end=SEARCH_END):
    # The clock controls stopping only, never a mathematical decision.
    if monotonic() >= end:
        raise TimeUp


# Strict reading: all proper subgraphs, not just induced subgraphs; cycles
# may have chords, and every positive multiple of k counts.
# K_(k+1) is critical and has (k+1)!/(2k) such cycles, all of length k.
# At smaller orders k colors suffice; at order k+1 a nonedge saves a color.
# A critical graph is connected and has minimum degree >= k: otherwise a
# component already needs too many colors, or a deleted vertex can be colored.


def degree_sequences(n, bound):
    """Stream nonincreasing complement degrees in increasing lexicographic order."""
    d = [0] * n

    def visit(i, hi):
        poll()
        if i == n:
            yield tuple(d)
            return
        for x in range(hi + 1):
            d[i] = x
            yield from visit(i + 1, x)

    yield from visit(0, bound)


def possible_degrees(d, k, target):
    n = len(d)
    if not d[0] or sum(d) % 2:
        return False

    # In the complement H, N_H[u] contained in N_H[v] implies that v
    # can copy u's color in G-v. A leaf of H gives just such a containment.
    if 1 in d:
        return False

    if k == 4:
        # Sum of common-neighbor counts over unordered pairs in G.
        s = sum(comb(n - 1 - x, 2) for x in d)
        pairs = comb(n, 2)
        q, r = divmod(s, pairs)
        # Twice the number of 4-cycles is the sum of C(common,2).
        # Balancing the common-neighbor counts minimizes this sum.
        if pairs * comb(q, 2) + r * q > 2 * target:
            return False

    for t in range(1, n + 1):
        if sum(d[:t]) > t * (t - 1) + sum(min(t, x) for x in d[t:]):
            return False
    return True


def realizations(d):
    """Stream potential canonical complement matrices, largest word first."""
    n = len(d)
    # Matrix order is vertex n-1 down to 0, so integer row comparison
    # agrees with lexicographic comparison in matrix order.
    deg = d[::-1]
    h = [0] * n

    def visit(i, word):
        poll()
        if i < 0:
            yield word, h
            return
        b = 1 << i
        need = deg[i] - h[i].bit_count()
        if not 0 <= need <= i:
            return

        must = followers = 0
        optional = []
        for j in range(i - 1, -1, -1):
            t = 1 << j
            left = deg[j] - h[j].bit_count()
            if not 0 <= left <= i:
                return
            if left == i:
                must |= t
            elif left:
                optional.append(t)
            # Equal-degree columns with identical previous entries can be
            # exchanged. A lex-max row puts its ones first within each tie.
            if j + 1 < i and deg[j] == deg[j + 1] and h[j] == h[j + 1]:
                followers |= t

        need -= must.bit_count()
        if not 0 <= need <= len(optional):
            return
        for extra in combinations(optional, need):
            poll()
            row = must | sum(extra)
            if row & followers & ~(row >> 1):
                continue
            full = h[i] | row
            closed = full | b
            for u in range(i + 1, n):
                a = 1 << u
                if not (closed & ~(h[u] | a)):
                    break  # Closed-neighborhood containment in H.
                keep = ~(a | b)
                if deg[u] == deg[i] and (h[u] & keep) < (full & keep):
                    break  # Swapping u and i would increase the matrix word.
            else:
                h[i] = full
                bits = row
                while bits:
                    a = bits & -bits
                    bits ^= a
                    h[a.bit_length() - 1] |= b
                yield from visit(i - 1, (word << i) | row)
                bits = row
                while bits:
                    a = bits & -bits
                    bits ^= a
                    h[a.bit_length() - 1] ^= b
                h[i] ^= row

    yield from visit(n - 1, 0)


def canonical(h):
    """Is this the greatest word among all degree-ordered labellings?"""
    groups = {}
    for v, row in enumerate(h):
        d = row.bit_count()
        groups[d] = groups.get(d, 0) | (1 << v)
    cells = tuple(groups[d] for d in sorted(groups, reverse=True))

    def better(i, cells):
        poll()
        if i <= 0:
            return False
        wanted = h[i] & ((1 << i) - 1)
        choices = cells[0]
        while choices:
            poll()
            b = choices & -choices
            choices ^= b
            neighbors = h[b.bit_length() - 1]
            if not neighbors:
                return False  # Only the degree-zero group remains.
            row = 0
            refined = []
            for block in (cells[0] ^ b,) + cells[1:]:
                ones = block & neighbors
                zeros = block ^ ones
                row = (row << block.bit_count()) | (
                    ((1 << ones.bit_count()) - 1) << zeros.bit_count()
                )
                if ones:
                    refined.append(ones)
                if zeros:
                    refined.append(zeros)
            # For this choice of vertex, putting neighbors first in each
            # unresolved block maximizes this row without changing earlier rows.
            if row > wanted or (row == wanted and better(i - 1, tuple(refined))):
                return True
        return False

    return not better(len(h) - 1, cells)


def connected(g):
    seen = todo = 1
    while todo:
        poll()
        b = todo & -todo
        todo ^= b
        new = g[b.bit_length() - 1] & ~seen
        todo |= new
        seen |= new
    return seen.bit_count() == len(g)


def colorable(g, k, live):
    classes = []

    def paint(left):
        poll()
        if left.bit_count() + len(classes) <= k:
            return True  # Each remaining vertex can have a fresh color.
        todo = left
        best = (-1, -1)
        while todo:
            b = todo & -todo
            todo ^= b
            adj = g[b.bit_length() - 1]
            blocked = sum(bool(adj & c) for c in classes)
            if blocked == k:
                return False
            score = (blocked, (adj & left).bit_count())
            if score > best:
                best, chosen, neighbors = score, b, adj

        rest = left ^ chosen
        for j, c in enumerate(classes):
            if not neighbors & c:
                classes[j] = c | chosen
                ok = paint(rest)
                classes[j] = c
                if ok:
                    return True
        if len(classes) < k:
            classes.append(chosen)
            ok = paint(rest)
            classes.pop()
            return ok
        return False

    return paint(live)


def critical(g, k):
    all_v = (1 << len(g)) - 1
    if colorable(g, k, all_v):
        return False
    for v, adj in enumerate(g):
        poll()
        b = 1 << v
        if not colorable(g, k, all_v ^ b):
            return False
        earlier = adj & (b - 1)
        while earlier:
            poll()
            a = earlier & -earlier
            earlier ^= a
            deleted = g.copy()
            deleted[v] ^= a
            deleted[a.bit_length() - 1] ^= b
            if not colorable(deleted, k, all_v):
                return False
    # Restoring a deleted vertex gives the (k+1)-color upper bound.
    # Every proper subgraph lies in one of the tested single deletions.
    return True


def cycle_equality(g, k, target):
    n = len(g)
    longest = n - n % k
    hits = 0

    def walk(v, unused, length, root_bit, second):
        nonlocal hits
        poll()
        if length % k == 0 and v > second and g[v] & root_bit:
            hits += 1
        if length == longest:
            return
        choices = g[v] & unused
        while choices and hits <= target:
            a = choices & -choices
            choices ^= a
            walk(a.bit_length() - 1, unused ^ a, length + 1, root_bit, second)

    for s in range(n - k + 1):
        poll()
        above = (1 << n) - (1 << (s + 1))
        choices = g[s] & above
        while choices and hits <= target:
            a = choices & -choices
            choices ^= a
            v = a.bit_length() - 1
            walk(v, above ^ a, 2, 1 << s, v)
        if hits > target:
            return False
    return hits == target


def verify(w):
    """Independent check using just the serialized vertices and edges."""
    k, n, edges = w["k"], w["n"], w["edges"]
    if type(k) is not int or type(n) is not int or k < 4 or n < k + 1:
        return False
    E = set()
    for u, v in edges:
        poll(VERIFY_END)
        if not (type(u) is int and type(v) is int and 0 <= u < v < n):
            return False
        if (u, v) in E:
            return False
        E.add((u, v))
    if len(E) == comb(n, 2):
        return False

    def admits(q, omitted=None, erased=None):
        vertices = [v for v in range(n) if v != omitted]
        prior = [[u for u in vertices if (u, v) in E and (u, v) != erased]
                 for v in vertices]
        colors = [-1] * n

        def assign(i, used):
            poll(VERIFY_END)
            if i == len(vertices):
                return True
            v = vertices[i]
            # Enumerate assignments in fixed vertex order, naming colors
            # by first use. Edges in E always run from smaller to larger.
            for c in range(min(q, used + 1)):
                if all(colors[u] != c for u in prior[i]):
                    colors[v] = c
                    if assign(i + 1, max(used, c + 1)):
                        return True
            return False

        return assign(0, 0)

    if admits(k) or not admits(k + 1):
        return False
    for v in range(n):
        poll(VERIFY_END)
        if not admits(k, omitted=v):
            return False
    for e in E:
        poll(VERIFY_END)
        if not admits(k, erased=e):
            return False

    # Unlike the search DFS, enumerate vertex subsets, then circular orders.
    # Both itertools iterators stream; neither stores its output catalogue.
    total = 0
    rhs = factorial(k + 1)
    for length in range(k, n + 1, k):
        for subset in combinations(range(n), length):
            poll(VERIFY_END)
            for tail in permutations(subset[1:]):
                poll(VERIFY_END)
                if tail[0] > tail[-1]:
                    continue
                path = (subset[0],) + tail
                if all((min(u, path[i - 1]), max(u, path[i - 1])) in E
                       for i, u in enumerate(path)):
                    total += 1
                    if 2 * k * total > rhs:
                        return False
    return 2 * k * total == rhs


def run():
    done = []
    current = degree = last_word = None
    degree_done = verifying = False

    def result(status, witness, note):
        checked = ("Connected noncomplete simple graphs of minimum degree >= k, "
                   "up to isomorphism; fully resolved (k,n) pairs: " + str(done))
        if current is not None and degree is not None:
            relation = "<=" if degree_done else "<"
            checked += (f"; at (k,n)={current}, nonincreasing complement degree "
                        f"tuples lexicographically {relation} {degree}")
            if not degree_done and last_word is not None:
                width = comb(current[1], 2)
                checked += (f"; also at tuple {degree}, canonical words >= "
                            f"{last_word:0{width}b} (greatest row-major strict "
                            "upper triangle of the degree-ordered complement)")
        return dict(status=status, checked=checked, witness=witness, note=note)

    def cost(job):
        k, n = job
        delta = n - k - 1
        # Cheap jobs first: degree <= 1 is disposed of analytically; otherwise
        # estimate work by a labelled upper bound using the missing-edge budget.
        m = comb(n, 2)
        bound = 0 if delta <= 1 else sum(comb(m, i) for i in range(n * delta // 2 + 1))
        return bound, n, -k

    try:
        jobs = sorted(((k, n) for k in range(4, 9) for n in range(k + 2, 11)),
                      key=cost)
        for k, n in jobs:
            current, degree = (k, n), None
            target = factorial(k + 1) // (2 * k)
            all_v = (1 << n) - 1
            for d in degree_sequences(n, n - k - 1):
                poll()
                degree, degree_done, last_word = d, False, None
                if possible_degrees(d, k, target):
                    for word, h in realizations(d):
                        poll()
                        g = [all_v ^ (1 << v) ^ h[v] for v in range(n)]
                        # Delay the full canonical test until after cheaper
                        # rejections. Only one labelling can reach cycle counting.
                        if (connected(g) and critical(g, k) and canonical(h)
                                and cycle_equality(g, k, target)):
                            w = dict(k=k, n=n, edges=[
                                [u, v] for u in range(n) for v in range(u + 1, n)
                                if g[u] & (1 << v)
                            ])
                            verifying = True
                            if not verify(w):
                                raise ArithmeticError("independent verification disagreed")
                            last_word = word
                            return result("counterexample", w,
                                          "Independent verification confirmed the witness.")
                        last_word = word
                degree_done = True
            done.append(current)
            current = None
        return result("none_found", None, "No graph in the stated range refutes uniqueness.")
    except TimeUp:
        if verifying:
            return result("error", None, "The candidate could not be verified before the deadline.")
        return result("none_found", None, "The time limit ended the search at the reported prefix.")
    except Exception as exc:
        return result("error", None, f"Search failed ({type(exc).__name__}: {exc}).")


if __name__ == "__main__":
    print(json.dumps(run(), separators=(",", ":")), flush=True)
```
