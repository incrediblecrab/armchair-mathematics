```python
from time import monotonic

DEADLINE = monotonic() + 880  # Leave time to unwind and emit the bounded JSON.
import json
from functools import lru_cache


class BudgetExpired(Exception):
    pass


def tick():
    if monotonic() >= DEADLINE:
        raise BudgetExpired


pop = getattr(int, "bit_count", lambda x: bin(x).count("1"))


def bits(mask):
    while mask:  # At most 16 iterations.
        b = mask & -mask
        yield b.bit_length() - 1
        mask ^= b


# A rooted tree is encoded as '(' + its child codes + ')'. Children are in
# descending (size, code) order. Generate one multiset at a time, never a
# catalogue of rooted trees or a Cartesian product of branch choices.
def wrap(children):
    return b"(" + b"".join(children) + b")"


def branches(total, limit, previous=None):
    tick()
    if not total:
        yield ()
        return
    for size in range(min(total, limit), 0, -1):
        for children in branches(size - 1, size - 1):
            tick()
            b = wrap(children)
            if previous is not None and len(previous) == len(b) and b > previous:
                continue
            for tail in branches(total - size, size, b):
                tick()
                yield (b,) + tail


def free_shapes(n):
    # A centroid has no branch larger than n/2. With two centroids, the
    # half-tree across their common edge comes first in either rooted code.
    # Keep the lexicographically smaller rooting; equal halves occur only once.
    for children in branches(n - 1, n // 2):
        tick()
        if len(children[0]) == n and children[0] > wrap(children[1:]):
            continue
        yield wrap(children)


def unpack(key):
    g, stack = [], []
    for c in key:
        if c == 40:
            v = len(g)
            g.append(0)
            if stack:
                u = stack[-1]
                g[v] |= 1 << u
                g[u] |= 1 << v
            stack.append(v)
        else:
            stack.pop()
    return tuple(g)


def orient(g):
    parent = [-2] * len(g)
    parent[0] = -1
    order = [0]
    for v in order:
        for u in bits(g[v]):
            if parent[u] == -2:
                parent[u] = v
                order.append(u)
    sub = [1 << i for i in range(len(g))]
    for v in reversed(order[1:]):
        sub[parent[v]] |= sub[v]
    return parent, order, sub


def key_of(g):
    n = len(g)
    parent, order, sub = orient(g)

    def rooted(v, p):
        children = [rooted(u, v) for u in bits(g[v]) if u != p]
        children.sort(key=lambda b: (len(b), b), reverse=True)
        return wrap(children)

    return min(
        rooted(v, -1) for v in order
        if n - pop(sub[v]) <= n // 2
        and all(pop(sub[u]) <= n // 2 for u in bits(g[v]) if parent[u] == v)
    )


def homogeneous_value(p, x, d):
    # d**degree * p(x/d), coefficients in descending order.
    value, scale = p[0], 1
    for c in p[1:]:
        scale *= d
        value = value * x + c * scale
    return value


@lru_cache(maxsize=4096)
def retained(key):
    tick()
    g = unpack(key)
    n = len(g)
    full = (1 << n) - 1
    parent, order, sub = orient(g)
    memo = {}

    def matching(s):
        # det(xI-A_s) = x**(size % 2) * matching(s)(x**2).
        if not s:
            return (1,)
        if s in memo:
            return memo[s]
        tick()
        for v in bits(s):
            neighbor = g[v] & s
            if not (neighbor & (neighbor - 1)):
                break
        else:
            raise ArithmeticError("induced forest has no leaf")
        rest = s ^ (1 << v)
        coeff = list(matching(rest))
        if len(coeff) < pop(s) // 2 + 1:
            coeff.append(0)
        if neighbor:
            for i, c in enumerate(matching(rest ^ neighbor), 1):
                coeff[i] -= c
        result = tuple(coeff)
        if len(memo) >= 512:
            memo.clear()
        memo[s] = result
        return result

    # y = lambda(T)**2 is between maximum degree and n-1: use the
    # diagonal of A**2 for the lower bound, and bipartite spectral symmetry
    # with trace(A**2) = 2(n-1) for the upper bound.
    lo, hi, den = max(map(pop, g)), n - 1, 1
    derivatives = None

    def sign_at_y(q):
        nonlocal lo, hi, den, derivatives
        if min(q) >= 0:
            return int(any(q))
        if max(q) <= 0:
            return -1

        # All conjugates of y are roots of matching(full), in [0,n-1].
        # If q(y) != 0 its algebraic norm is a nonzero integer. Thus
        # |q(y)| >= 1/B**(floor(n/2)-1), including when y is rational.
        B = 0
        for c in q:
            B = B * (n - 1) + abs(c)
        inverse_gap = B ** (n // 2 - 1)
        while True:
            tick()
            low = high = q[0]
            scale = 1
            for c in q[1:]:
                scale *= den
                low = low * (lo if low >= 0 else hi) + c * scale
                high = high * (hi if high >= 0 else lo) + c * scale
            if low > 0:
                return 1
            if high < 0:
                return -1
            if max(-low, high) * inverse_gap < scale:
                return 0

            if derivatives is None:
                p = matching(full)
                derivatives = [p]
                while len(p) > 1:
                    p = tuple(a * (len(p) - 1 - i) for i, a in enumerate(p[:-1]))
                    derivatives.append(p)
            mid = lo + hi
            den *= 2
            # At or above the largest root all derivatives are nonnegative.
            # Conversely, a nonnegative Taylor expansion excludes a root
            # strictly to its right.
            value = homogeneous_value(derivatives[0], mid, den)
            if value < 0 or any(homogeneous_value(p, mid, den) < 0
                                for p in derivatives[1:]):
                lo, hi = mid, 2 * hi
            elif value == 0:
                lo = hi = mid
            else:
                lo, hi = 2 * lo, mid

    def unique_best(side, endpoint):
        others = side ^ (1 << endpoint)
        if not others:
            return True
        base = matching(others)
        for u in bits(others):
            tick()
            alt = matching(side ^ (1 << u))
            if sign_at_y(tuple(a - b for a, b in zip(alt, base))) >= 0:
                return False
        return True

    # Strict reading: f joins distinct vertices nonadjacent in the ORIGINAL
    # tree. Thus among cross-component pairs only the deleted edge is excluded.
    # At t=lambda(T), both component resolvents are positive definite.
    # Joining a,b gives spectral radius >= t iff R_A[a,a]*R_B[b,b] >= 1:
    # the determinant lemma gives equality at the joined tree's Perron root,
    # and the product strictly decreases above both component radii. For the
    # original endpoints it equals 1. Hence no alternative succeeds iff BOTH
    # endpoints are unique maximizers in their own components. By Cramer's
    # rule their diagonals have common denominator and vertex-deleted
    # characteristic-polynomial numerators. This tests all pairs implicitly.
    for v in reversed(order[1:]):
        tick()
        if unique_best(sub[v], v) and unique_best(full ^ sub[v], parent[v]):
            return True
    return False


def successors(g):
    for v, adj in enumerate(g):
        if pop(adj) < 2:
            continue
        for first in bits(adj):
            previous, u = v, first
            while True:
                tick()
                degree = pop(g[u])
                if degree >= 2 and v < u:
                    # Opposite directions give isomorphic results by path
                    # reversal. A leaf source does nothing; a leaf target
                    # gives an isomorphic tree by the same reversal.
                    moved = adj ^ (1 << first)
                    h = list(g)
                    h[v] = 1 << first
                    h[u] |= moved
                    for x in bits(moved):
                        h[x] = (h[x] ^ (1 << v)) | (1 << u)
                    yield key_of(h)
                if degree != 2:
                    break
                nxt = (g[u] ^ (1 << previous)).bit_length() - 1
                previous, u = u, nxt


@lru_cache(maxsize=8192)
def reaches(key):
    # Compute membership in the reverse-reached set without storing the
    # directed graph. Every nontrivial shift loses exactly one nonleaf.
    tick()
    g = unpack(key)
    if any(pop(row) == len(g) - 1 for row in g):
        return retained(key)  # A zero-step sequence is allowed only in-class.
    for child in successors(g):
        if reaches(child):
            return retained(key)
    return False


# Independent verifier: labelled edge lists, explicit cuts and nonedges,
# explicit ordered shift paths, and an independent spectral comparison.
def verify(n, edges):
    def adjacency(E):
        a = [[] for _ in range(n)]
        for i, j in E:
            a[i].append(j)
            a[j].append(i)
        return a

    def parents(a, start):
        p = [-1] * n
        p[start] = start
        queue = [start]
        for v in queue:
            for u in a[v]:
                if p[u] < 0:
                    p[u] = v
                    queue.append(u)
        return p

    if (not 2 <= n <= 16 or len(edges) != n - 1 or len(set(edges)) != n - 1
            or not all(0 <= i < j < n for i, j in edges)
            or -1 in parents(adjacency(edges), 0)):
        return False

    @lru_cache(maxsize=1024)
    def characteristic(E):
        # In a forest the nonidentity cycles in a determinant term must
        # be disjoint edge transpositions. Enumerate their matchings directly.
        masks = [(1 << a) | (1 << b) for a, b in E]
        coeff = [0] * (n // 2 + 1)

        def visit(start, used, k):
            tick()
            coeff[k] += -1 if k % 2 else 1
            for j in range(start, len(masks)):
                if not used & masks[j]:
                    visit(j + 1, used | masks[j], k + 1)

        visit(0, 0, 0)
        return tuple(coeff)

    def strictly_above(p, x, d):
        # Coefficients of d**deg * p((z+x)/d). For a real-rooted monic
        # polynomial these are all positive iff every shifted root is < 0.
        s, power = [1], 1
        for a in p[1:]:
            power *= d
            s = ([s[0]] + [s[i] + x * s[i - 1] for i in range(1, len(s))]
                 + [x * s[-1] + a * power])
        return all(c > 0 for c in s)

    @lru_cache(maxsize=1024)
    def at_least(p, q):
        if p == q:
            return True
        # The square-free part of p*q is monic integral, has degree <= n,
        # and all its roots lie in [0,n]. Its discriminant is a nonzero
        # integer. With H=n(n-1)/2, distinct roots are therefore at least
        # n**(-(H-1)) apart (bound every other pairwise gap by n).
        lo, hi, d = 0, n, 1
        H = n * (n - 1) // 2
        for _ in range((H + 1) * n.bit_length() + 1):
            tick()
            mid = lo + hi
            d *= 2
            left_p = strictly_above(p, mid, d)
            left_q = strictly_above(q, mid, d)
            if left_p != left_q:
                return not left_p
            if left_p:
                lo, hi = 2 * lo, mid
            else:
                lo, hi = mid, 2 * hi
        return True  # Same interval narrower than the separation bound: equal.

    @lru_cache(maxsize=1024)
    def nonsustainable(E):
        old = characteristic(E)
        for j, (a, _) in enumerate(E):
            tick()
            forest = E[:j] + E[j + 1:]
            side = parents(adjacency(forest), a)
            success = False
            for i in range(n):
                tick()
                for k in range(i + 1, n):
                    if (side[i] < 0) == (side[k] < 0) or (i, k) in E:
                        continue
                    new = tuple(sorted(forest + ((i, k),)))
                    if at_least(characteristic(new), old):
                        success = True
                        break
                if success:
                    break
            if not success:
                return True
        return False

    @lru_cache(maxsize=1024)
    def path_to_star(E):
        tick()
        if not nonsustainable(E):
            return False
        a = adjacency(E)
        if any(len(row) == n - 1 for row in a):
            return True
        for v in range(n):
            p = parents(a, v)
            for u in range(n):
                tick()
                if u == v:
                    continue
                path = [u]
                while path[-1] != v:
                    path.append(p[path[-1]])
                if any(len(a[x]) != 2 for x in path[1:-1]):
                    continue
                # These cases only relabel the same class. Such a step can
                # be removed and its relabelling applied to the entire suffix.
                if len(a[v]) == 1 or len(a[u]) == 1:
                    continue
                changed = set(E)
                for x in a[v]:
                    if x != path[-2]:
                        changed.remove((min(v, x), max(v, x)))
                        changed.add((min(u, x), max(u, x)))
                if path_to_star(tuple(sorted(changed))):
                    return True
        return False

    return nonsustainable(edges) and not path_to_star(edges)


def main():
    done = []
    active = None
    mapped = screened = 0
    verifying = False
    witness = None
    status = "none_found"
    note = "No counterexample occurred in the fully screened range."
    try:
        # No exhaustive reachability range was reported. Orders 0 and 1
        # have no edge and hence cannot be non-sustainable.
        for n in range(2, 17):
            tick()
            active, mapped, screened = n, 0, 0
            reaches.cache_clear()
            retained.cache_clear()
            # Fixed 4 KiB output bitmap, not a catalogue of trees. Bit i
            # identifies the i-th streamed free shape. Check capacity rather
            # than trusting a published enumeration count.
            marked = bytearray(4096)
            for key in free_shapes(n):
                tick()
                if mapped >= 8 * len(marked):
                    raise ArithmeticError("reverse-set bitmap capacity exceeded")
                if reaches(key):
                    marked[mapped // 8] |= 1 << (mapped % 8)
                mapped += 1

            for i, key in enumerate(free_shapes(n)):
                tick()
                if not (marked[i // 8] & (1 << (i % 8))) and retained(key):
                    verifying = True
                    g = unpack(key)
                    E = tuple((v, u) for v in range(n) for u in bits(g[v]) if v < u)
                    if not verify(n, E):
                        raise ArithmeticError("independent witness verification disagreed")
                    witness = {
                        "n": n, "vertices": list(range(n)), "edges": E,
                        "class_index": i,
                        "reverse_reached": {
                            "encoding": "Zero-based free_shapes(n) yield order; "
                                        "index j is present iff byte j//8 has bit j%8 set.",
                            "class_count": mapped,
                            "bytes_hex": marked[:(mapped + 7) // 8].hex(),
                        },
                    }
                    screened += 1
                    status = "counterexample"
                    note = "Independent labelled verification excluded every in-class route to the star."
                    break
                screened += 1
            if witness is not None:
                break
            if screened != mapped:
                raise ArithmeticError("class stream lengths disagreed")
            done.append((n, screened))
            active = None

    except BudgetExpired:
        if verifying:
            status = "error"
            note = "The time budget expired during independent verification of a candidate."
        else:
            note = "The time budget expired without a verified counterexample."
    except Exception as exc:
        status, witness = "error", None
        note = "Search stopped on {}: {}.".format(type(exc).__name__, exc)

    checked = "Fully screened orders (n:class count): " + (
        ", ".join("{}:{}".format(n, k) for n, k in done) or "none"
    )
    if active is not None:
        checked += (
            "; n={}: reverse membership computed for the first {} classes, "
            "counterexample screening completed for the first {} classes, "
            "both in free_shapes(n) order"
        ).format(active, mapped, screened)
    print(json.dumps({"status": status, "checked": checked, "witness": witness,
                      "note": note}, separators=(",", ":")))


if __name__ == "__main__":
    main()
```
