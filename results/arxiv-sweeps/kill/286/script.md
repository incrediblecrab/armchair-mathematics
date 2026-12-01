```python
from time import monotonic

START = monotonic()
DEADLINE = START + 860
import json
from collections import deque
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, permutations
from math import factorial


class OutOfTime(Exception):
    pass


def tick():
    if monotonic() >= DEADLINE:
        raise OutOfTime


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


def bits(mask):
    while mask:  # At most 10 iterations.
        b = mask & -mask
        yield b.bit_length() - 1
        mask ^= b


def flood(a, mask):
    seen = todo = mask & -mask
    while todo:
        b = todo & -todo
        todo ^= b
        new = a[b.bit_length() - 1] & mask & ~seen
        seen |= new
        todo |= new
    return seen


def edges(a):
    return [(i, j) for i, row in enumerate(a) for j in bits(row) if i < j]


def complement(a):
    full = (1 << len(a)) - 1
    return tuple(full ^ (1 << i) ^ row for i, row in enumerate(a))


def realizations(ds):
    """Stream representatives, possibly with repetitions, of a degree sequence."""
    n = len(ds)
    a = [0] * n

    def visit(i):
        tick()
        if i == n:
            yield tuple(a)
            return
        need = ds[i] - a[i].bit_count()
        if not 0 <= need <= n - i - 1:
            return
        for js in combinations(range(i + 1, n), need):
            tick()
            m = sum(1 << j for j in js)
            # Within a degree class, order unprocessed vertices by their
            # adjacency columns to processed vertices, 1 first. Tied columns
            # can still be permuted freely, so no isomorphism type is lost.
            if any(ds[j] == ds[j + 1] and a[j] == a[j + 1]
                   and not (m >> j & 1) and (m >> (j + 1) & 1)
                   for j in range(i + 1, n - 1)):
                continue
            if any(not 0 <= ds[j] - a[j].bit_count() - (m >> j & 1) <= n - i - 2
                   for j in range(i + 1, n)):
                continue
            a[i] |= m
            for j in js:
                a[j] |= 1 << i
            yield from visit(i + 1)
            for j in js:
                a[j] ^= 1 << i
            a[i] ^= m

    yield from visit(0)


def minimal_graphs(n, d):
    # Every connected graph of minimum degree >= d contains an edge-minimal
    # such spanning graph. Adding edges on either side cannot disconnect FS.
    # A minimal graph has minimum degree exactly d: if all degrees exceed
    # d >= 1, an edge of a cycle could be deleted.
    q = n - 1 - d
    full = (1 << n) - 1
    for tail in combinations_with_replacement(range(q + 1), n - 1):
        tick()
        ds = (q,) + tail[::-1]
        if sum(ds) % 2:
            continue
        for h in realizations(ds):
            tick()
            a = complement(h)
            if flood(a, full) != full:
                continue
            for i, j in edges(a):
                if ds[i] == q or ds[j] == q:
                    continue
                b = list(a)
                b[i] ^= 1 << j
                b[j] ^= 1 << i
                if flood(b, full) == full:
                    break
            else:
                yield a


@lru_cache(maxsize=256)
def vertex_connectivity(a):
    n = len(a)
    full = (1 << n) - 1
    best = min(r.bit_count() for r in a)
    for deleted in range(1, full):
        tick()
        s = deleted.bit_count()
        if s < best and flood(a, full ^ deleted) != full ^ deleted:
            best = s
    return best


def enlarge(a, kappa):
    # For adjacent labels u,v, delete the sites of all other labels not
    # friendly to both. If fewer than kappa sites were deleted, there is a
    # path between u,v. Move u along it, swap with v, then move v back:
    # this exchanges just u,v, independently of their starting sites.
    n = len(a)
    full = (1 << n) - 1
    good = [0] * n
    for u, v in edges(a):
        bad = full & ~((1 << u) | (1 << v) | (a[u] & a[v]))
        if bad.bit_count() < kappa:
            good[u] |= 1 << v
            good[v] |= 1 << u
    group = []
    for u in range(n):
        seen = todo = 1 << u
        while todo:
            b = todo & -todo
            todo ^= b
            new = good[b.bit_length() - 1] & ~seen
            todo |= new
            seen |= new
        group.append(seen)
    # Within each group arbitrary relabellings are reachable. Between two
    # groups having an edge, relabel to use that edge, swap, and undo the
    # relabelling. Thus none of these added edges changes FS components.
    out = []
    for u in range(n):
        row = group[u]
        for i in bits(group[u]):
            for j in bits(a[i]):
                row |= group[j]
        out.append(row ^ (1 << u))
    return tuple(out)


def easily_connected(x, y):
    n = len(x)
    while True:
        tick()
        if any(all(r.bit_count() == n - 1 for r in a) for a in (x, y)):
            return True  # Edge transpositions of a connected graph generate S_n.
        yy = enlarge(y, vertex_connectivity(x))
        xx = enlarge(x, vertex_connectivity(yy))  # Invert the bijections.
        if (xx, yy) == (x, y):
            return False
        x, y = xx, yy


def swap(p, i, j):
    q = list(p)
    q[i], q[j] = q[j], q[i]
    return tuple(q)


def fs_cut(x, y):
    """None means connected; otherwise return a permutation and a separating cut."""
    n = len(x)
    ident = tuple(range(n))
    ex = edges(x)

    def moves(p):
        tick()
        for i, j in ex:
            if y[p[i]] >> p[j] & 1:
                yield swap(p, i, j)

    # Connected iff every nonidentity state reaches a lexicographically
    # smaller state. Usually this local BFS stops after a single exchange.
    def local(p):
        seen = {p}
        todo = deque([p])
        overflow = False
        while todo:
            tick()
            for q in moves(todo.popleft()):
                if q < p:
                    return True, None
                if q not in seen:
                    if len(seen) >= min(256, 2 * n * n):
                        overflow = True
                    else:
                        seen.add(q)
                        todo.append(q)
        return (None, None) if overflow else (False, seen)

    for p in permutations(ident):
        tick()
        if p == ident:
            continue
        ok, cut = local(p)
        if ok is False:
            return p, cut, cut.__contains__
        if ok is None:
            break
    else:
        return None

    # Contract a forest of strictly descending legal swaps. Stream the
    # quotient edges; store only roots, with a polynomial and an absolute cap.
    @lru_cache(maxsize=512)
    def root(p):
        while True:
            tick()
            q = next((q for q in moves(p) if q < p), None)
            if q is None:
                return p
            p = q

    parent = {}
    cap = min(2048, 2 * n ** 3)

    def find(p):
        while parent[p] != p:
            tick()
            parent[p] = parent[parent[p]]
            p = parent[p]
        return p

    def join_all():
        for p in permutations(ident):
            tick()
            r = root(p)
            if r not in parent:
                if len(parent) == cap:
                    return False
                parent[r] = r
            for q in moves(p):
                if q < p:  # Its root has already been inserted.
                    a, b = find(r), find(root(q))
                    if a != b:
                        parent[a] = b
        return True

    if join_all():
        base = find(ident)
        for p in parent:
            tick()
            if find(p) != base:
                return p, None, lambda q: find(root(q)) != base
        return None

    # Exact low-space fallback, not an inference from exceeding a cache cap.
    depth = (factorial(n) - 2).bit_length()

    @lru_cache(maxsize=256)
    def reaches(p, q, h):
        tick()
        if p == q:
            return True
        if not h:
            return any(v == q for v in moves(p))
        for m in permutations(ident):
            tick()
            if reaches(p, m, h - 1) and reaches(m, q, h - 1):
                return True
        return False

    for p in permutations(ident):
        tick()
        if not reaches(ident, p, depth):
            return p, None, lambda q: not reaches(ident, q, depth)
    return None


def payoffs(a, n, d, e):
    k = len(a)
    h = complement(a)
    rows = [[n * int(i == j) for j in range(k)] for i in range(k)]
    for graph, degree in ((a, d), (h, e)):
        for i, row in enumerate(graph):
            closed = row | (1 << i)
            rows.append([n * (closed >> j & 1) - degree for j in range(k)])
    return rows


def alternative(rows, n):
    # For normalized nonnegative w the desired common slack is
    # min(rows*w)/n, including the positivity rows n*I. Put B=n+1.
    # Maximize sum(x) with (B-rows)x <= 1, x >= 0. The normalized
    # x gives strictly positive slack iff the optimum exceeds 1/B.
    # The slack basis is feasible and all entries of B-rows are positive.
    B = n + 1
    m, k = len(rows), len(rows[0])
    cols = m + k
    tab = [[B - v for v in row] + [int(i == j) for j in range(m)] + [1]
           for i, row in enumerate(rows)]
    tab.append([-1] * k + [0] * (m + 1))
    basis = list(range(k, cols))
    den = 1
    while True:
        tick()
        c = next((j for j in range(cols) if tab[-1][j] < 0), None)
        if c is None or B * tab[-1][-1] > den:
            break
        r = None
        for i in range(m):
            if tab[i][c] <= 0:
                continue
            if r is None:
                r = i
            else:
                lhs = tab[i][-1] * tab[r][c]
                rhs = tab[r][-1] * tab[i][c]
                if lhs < rhs or (lhs == rhs and basis[i] < basis[r]):
                    r = i
        require(r is not None, "unbounded packing tableau")
        pivot = tab[r]
        v = pivot[c]
        # Fraction-free Gauss-Jordan with a common determinant denominator;
        # Bland entering/leaving rules cover degenerate vertices.
        for i, row in enumerate(tab):
            tick()
            if i != r:
                z = row[c]
                tab[i] = [(v * f - z * g) // den for f, g in zip(row, pivot)]
        den = v
        basis[r] = c
    if B * tab[-1][-1] > den:
        w = [0] * k
        for i, j in enumerate(basis):
            if j < k:
                w[j] = tab[i][-1]
        require(min(w) > 0 and all(sum(f * g for f, g in zip(row, w)) > 0
                                   for row in rows), "invalid strict primal certificate")
        return True, w  # Divide by sum(w) to obtain the rational weights.
    z = tab[-1][k:cols]
    require(min(z) >= 0 and any(z) and
            all(sum(z[i] * rows[i][j] for i in range(m)) <= 0 for j in range(k)),
            "invalid dual certificate")
    return False, z


def has_weighting(n, d, e):
    # Strict reading: ONE weight vector, both graphs connected, both
    # inequalities strict. Adding the two closed sums gives 1+w(v);
    # thus k*(d+e-n) < n, with equality excluded even for rational weights.
    gap = d + e - n
    require(gap > 0, "unbounded witness order in finite enumeration")
    for k in range(2, (n - 1) // gap + 1):
        tick()
        degs = [j for j in range(1, k - 1)
                if (k - 1 - j) * gap < n - d and j * gap < n - e]
        for ds in combinations_with_replacement(degs, k):
            tick()
            if sum(ds) % 2:
                continue
            for a in realizations(ds[::-1]):
                tick()
                full = (1 << k) - 1
                if flood(a, full) != full or flood(complement(a), full) != full:
                    continue
                if alternative(payoffs(a, n, d, e), n)[0]:
                    return True
    return False


def set_connected(g):
    reached = {0}
    stack = [0]
    while stack:
        tick()
        new = g[stack.pop()] - reached
        reached.update(new)
        stack.extend(new)
    return len(reached) == len(g)


def verify(n, d, e, x, y, result):
    # Independent domain and FS-cut checks on the ORIGINAL graphs. The cut
    # predicate, if supplied instead of a small set, is an untrusted proposal:
    # only separation and closure under every defining move certify it.
    X, Y = [[set(bits(row)) for row in a] for a in (x, y)]
    for graph, degree in ((X, d), (Y, e)):
        require(len(graph) == n and 0 <= degree <= n and
                all(i not in graph[i] and all(0 <= j < n and i in graph[j]
                                              for j in graph[i]) for i in range(n))
                and set_connected(graph) and min(map(len, graph)) == degree,
                "invalid graph or degree in candidate")
    p, small, inside = result
    ident = tuple(range(n))
    require(tuple(sorted(p)) == ident and inside(p) and not inside(ident),
            "proposed cut does not separate the bijections")
    for s in small if small is not None else permutations(ident):
        tick()
        if not inside(s):
            continue
        require(tuple(sorted(s)) == ident, "non-bijection in proposed cut")
        for i in range(n):
            for j in X[i]:
                if j < i and s[j] in Y[s[i]]:
                    t = list(s)
                    t[i], t[j] = s[j], s[i]
                    require(inside(tuple(t)), "proposed cut has a crossing move")

    # Independent exhaustive enumeration by single-edge Gray-code flips.
    # Sorting degrees only removes redundant labellings. The LP routine is
    # merely a certificate supplier here: verify its multipliers against the
    # literal closed sets, not its optimum, status, or search graph generator.
    k = 2
    require(d + e > n, "missing finite-order bound in verifier")
    while k * (d + e - n) < n:
        tick()
        pairs = list(combinations(range(k), 2))
        V = set(range(k))
        G = [set() for _ in range(k)]
        for index in range(1 << len(pairs)):
            tick()
            if index:
                i, j = pairs[(index & -index).bit_length() - 1]
                G[i].symmetric_difference_update((j,))
                G[j].symmetric_difference_update((i,))
            if any(len(G[i]) < len(G[i + 1]) for i in range(k - 1)):
                continue
            H = [V - {i} - G[i] for i in range(k)]
            if not set_connected(G) or not set_connected(H):
                continue
            sets = [graph[i] | {i} for graph in (G, H) for i in range(k)]
            bounds = [d] * k + [e] * k
            # Outside each closed set every vertex weighs > (d+e-n)/n.
            if any(n - (k - len(S)) * (d + e - n) <= b
                   for S, b in zip(sets, bounds)):
                continue
            rows = [[n if j == i else 0 for j in range(k)] for i in range(k)]
            rows.extend([[n * int(j in S) - b for j in range(k)]
                         for S, b in zip(sets, bounds)])
            primal, z = alternative(rows, n)
            require(not primal and len(z) == 3 * k and min(z) >= 0 and any(z),
                    "no nonnegative separating certificate")
            for j in range(k):
                coeff = n * z[j]
                for multiplier, S, b in zip(z[k:], sets, bounds):
                    coeff += multiplier * ((n if j in S else 0) - b)
                require(coeff <= 0, "separating certificate failed direct evaluation")
            # A nonzero nonnegative combination of strictly positive slacks
            # would be positive, whereas every weight coefficient is <= 0.
        k += 1


def blocks():
    # Separate relabellings and swapping the sides preserve the question.
    # For a fixed graph pair it suffices to test its actual degree ratios:
    # increasing thresholds to those ratios preserves absence of a weighting.
    for n in range(4, 11):
        for high in ((True, False) if n <= 8 else (True,)):
            for e in range(n - 1, 0, -1):
                for d in range(1, e + 1):
                    tick()
                    if (8 * (d + e) >= 9 * n) == high:
                        yield n, d, e


def main():
    global DEADLINE
    finished = count = 0
    last = active = None
    verifying = False
    proven_connected = []
    status, witness = "none_found", None
    note = "No counterexample occurred in the completed search."
    try:
        for active in blocks():
            n, d, e = active
            count = 0
            # Cheapest order k>=5 with (k-2)/k > e/n. Its cycle has
            # connected complement. This also resolves all d+e<=n blocks:
            # d/n<=1/2 and k <= max(5,2*n/d+1), hence 3/k>d/n.
            k = max(5, 2 * n // (n - e) + 1)
            if e == n - 1 or any(n == m and d >= a and e >= b
                                 for m, a, b in proven_connected):
                pass
            elif 3 * n > k * d and (k - 2) * n > k * e:
                pass
            else:
                weighted = False
                for y in minimal_graphs(n, e):
                    tick()
                    for x in minimal_graphs(n, d):
                        tick()
                        if d == e and x > y:
                            continue
                        if not easily_connected(x, y):
                            result = fs_cut(x, y)
                            if result is not None:
                                if has_weighting(n, d, e):
                                    weighted = True
                                    break
                                verifying = True
                                DEADLINE = START + 885
                                verify(n, d, e, x, y, result)
                                witness = {
                                    "n": n, "alpha": [d, n], "beta": [e, n],
                                    "vertices": list(range(n)),
                                    "X_edges": edges(x), "Y_edges": edges(y),
                                    "unreachable_from_identity": list(result[0]),
                                    "max_possible_weighting_order": (n - 1) // (d + e - n)
                                }
                                status = "counterexample"
                                note = "The FS cut and exclusion of every admissible weighting were independently verified."
                                break
                        count += 1
                    if weighted or witness is not None:
                        break
                if witness is not None:
                    break
                if not weighted:
                    proven_connected.append(active)
            finished += 1
            last, active, count = active, None, 0
    except OutOfTime:
        note = ("Time expired during independent verification; the candidate is not reported."
                if verifying else "The wall-time guard stopped the search before the next case was certified.")
    except Exception as exc:
        status, witness = "error", None
        note = f"Search failed with {type(exc).__name__}: {exc}."

    checked = (
        "Thresholds (alpha,beta)=(d/n,e/n), up to side exchange; n=4..10 ascending; "
        "within each n first 8(d+e)>=9n, then its complement only for n<=8; "
        "within each band e=n-1..1 descending and d=1..e ascending. "
        f"First {finished} degree blocks complete, last={last}; "
        "a complete block covers all connected pairs with those exact minima."
    )
    if active is not None:
        checked += (f" In block {active}, first {count} emitted minimal pairs "
                    "(Y outer, X inner, x<=y for equal minima) certified connected.")
    if witness is not None:
        checked += " The next emitted pair is the verified witness."
    print(json.dumps({"status": status, "checked": checked, "witness": witness, "note": note},
                     separators=(",", ":")))


if __name__ == "__main__":
    main()
```
