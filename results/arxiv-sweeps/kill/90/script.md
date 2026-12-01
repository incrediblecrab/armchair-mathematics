```python
import time

START = time.monotonic()
LIMIT = 870  # Leave time for unwinding and emitting the final JSON line.

import json
from collections import Counter, deque
from fractions import Fraction as F
from math import gcd


class Deadline(Exception):
    pass


def poll():
    if time.monotonic() - START >= LIMIT:
        raise Deadline()


def require(condition, message):
    if not condition:
        raise ValueError(message)


def low(n):
    return (1 << n) - 1


def weight(x):
    return bin(x).count("1")


def choose2(n):
    return n * (n - 1) // 2


# These five arrays are stored without the terminal b_d or initial c_0.
SMALL = {
    "Dodecahedron": ((3, 2, 1, 1, 1), (1, 1, 1, 2, 3)),
    "Tutte12": ((3, 2, 2, 2, 2, 2), (1, 1, 1, 1, 1, 3)),
    "LineTutte12": ((4, 2, 2, 2, 2, 2), (1, 1, 1, 1, 1, 2)),
    "BiggsSmith": ((3, 2, 2, 2, 1, 1, 1), (1, 1, 1, 1, 1, 1, 3)),
    "Foster": ((3, 2, 2, 2, 2, 1, 1, 1), (1, 1, 1, 1, 2, 2, 2, 3)),
}

DEFINITION = {
    "C": "C(n): integers modulo n, adjacent by difference +1 or -1.",
    "H": "H(m,q): length-m words on 0,...,q-1, adjacent in one coordinate.",
    "J": "J(n,m): m-subsets of an n-set, adjacent by one exchange.",
    "FJ": "FJ(m): J(2m,m) modulo complementation; classes adjacent if representatives are adjacent.",
    "FC": "FC(n): the binary n-cube modulo complementation; classes adjacent if representatives are adjacent.",
    "HC": "HC(n): even subsets of an n-set, adjacent by symmetric difference of size two.",
    "O": "O(m): m-subsets of a (2m+1)-set, adjacent when disjoint.",
    "M": "M(m): m- and (m+1)-subsets of a (2m+1)-set, adjacent by strict inclusion.",
    "DG2": "DG2(m): m- and (m+1)-subspaces of F_2^(2m+1), adjacent by strict inclusion.",
    "Sp2": "Sp2(m): maximal totally isotropic subspaces of F_2^(2m) for the polar form of Q(x,y)=x.y, adjacent in codimension one.",
    "Dp2": "Dp2(m): all maximal totally singular m-subspaces of F_2^(2m) for Q(x,y)=x.y, including both families, adjacent in codimension one.",
}


def cases(d, k):
    # Cost of screening is governed by quotient degree, not graph order.
    # Whole bins are streamed by increasing (d,k); this is not a claim to
    # enumerate all known distance-regular graphs in the parameter box.
    if k == 2:
        yield ("C", 2 * d)
        yield ("C", 2 * d + 1)
    if k % d == 0:
        yield ("H", d, 1 + k // d)
        if k // d >= d:
            yield ("J", d + k // d, d)
    for n in (2 * d, 2 * d + 1):
        if k == n:
            yield ("FC", n)
        if k == choose2(n):
            yield ("HC", n)
        if k == n * n:
            yield ("FJ", n)
    if k == d + 1:
        yield ("O", d)
    if d % 2:
        m = d // 2
        if k == m + 1:
            yield ("M", m)
        if k == low(m + 1):
            yield ("DG2", m)
    if k == low(d):
        yield ("Dp2", d)
    if k == 2 * low(d):
        yield ("Sp2", d)
    for name in SMALL:
        b, _ = SMALL[name]
        if (len(b), b[0]) == (d, k):
            yield (name,)


def array(g, d):
    f = g[0]
    if f in SMALL:
        b, c = SMALL[f]
        return list(b) + [0], [0] + list(c)
    n = g[1]
    b, c = [], []
    for i in range(d + 1):
        if f == "C":
            ci = int(i > 0) + int(n == 2 * d and i == d)
            bi = 2 - ci
        elif f == "H":
            bi, ci = (n - i) * (g[2] - 1), i
        elif f == "J":
            m = g[2]
            bi, ci = (m - i) * (n - m - i), i * i
        elif f == "FJ":
            bi = (n - i) ** 2
            ci = i * i * (2 if n == 2 * d and i == d else 1)
        elif f == "FC":
            bi, ci = n - i, n if n == 2 * d and i == d else i
        elif f == "HC":
            bi, ci = choose2(n - 2 * i), choose2(2 * i)
        elif f in ("O", "M", "DG2"):
            h = (i + 1) // 2
            ci = low(h) if f == "DG2" else h
            bi = (low(n + 1) if f == "DG2" else n + 1) - ci
        elif f in ("Dp2", "Sp2"):
            bi = (1 << (i + int(f == "Sp2"))) * low(n - i)
            ci = low(i)
        else:
            raise ValueError("unknown construction")
        b.append(bi if i < d else 0)
        c.append(ci)
    return b, c


# Integer polynomials in ascending coefficient order; [] is zero.
def lin(p, a, q, b):
    r = [a * (p[i] if i < len(p) else 0) + b * (q[i] if i < len(q) else 0)
         for i in range(max(len(p), len(q)))]
    while r and not r[-1]:
        r.pop()
    return r


def poly_gcd(a, b):
    while b:
        poll()
        while a and len(a) >= len(b):
            poll()
            s = [0] * (len(a) - len(b)) + b
            a = lin(a, b[-1], s, -a[-1])
            content = 0
            for x in a:
                content = gcd(content, x)
            if content > 1:
                a = [x // content for x in a]
        a, b = b, a
    return a


def ev(p, x):
    s = 0
    for v in reversed(p):
        s = s * x + v
    return s


def variations(values):
    last = changes = 0
    for v in values:
        if v:
            sign = 1 if v > 0 else -1
            changes += int(last == -sign)
            last = sign
    return changes


def mul_box(a, b):
    v = (a[0] * b[0], a[0] * b[1], a[1] * b[0], a[1] * b[1])
    return min(v), max(v)


class SecondRoot:
    def __init__(self, minors, k):
        # The quotient is similar to a symmetric Jacobi matrix with strictly
        # positive off-diagonals. Its roots are simple; variations of the
        # leading minors of xI-B count roots strictly greater than x.
        self.p = minors[-1]
        l, h = F(-k - 1), F(k + 1)
        left_ok = right_ok = False
        while not (left_ok and right_ok):
            poll()
            m = (l + h) / 2
            v = [ev(p, m) for p in minors]
            above = variations(v)
            if v[-1] == 0 and above == 1:
                l = h = m
                break
            if above >= 2:
                l, left_ok = m, above == 2 and v[-1] != 0
            else:
                h, right_ok = m, above == 1 and v[-1] != 0
        self.l, self.h = l, h
        self.left_positive = ev(self.p, l) > 0

    def sign(self, q):
        if not q:
            return 0
        tested_tie = False
        while True:
            poll()
            l, h = self.l, self.h
            if l == h:
                v = ev(q, l)
                return int(v > 0) - int(v < 0)
            a = b = 0
            for v in reversed(q):
                a, b = mul_box((a, b), (l, h))
                a, b = a + v, b + v
            if a > 0 or b < 0:
                return 1 if a > 0 else -1
            if not tested_tie:
                # The endpoints are nonroots and the open interval contains
                # just one simple root of p, so this detects equality exactly.
                common = poly_gcd(self.p, q)
                if len(common) > 1 and ev(common, l) * ev(common, h) < 0:
                    return 0
                tested_tie = True
            m = (l + h) / 2
            v = ev(self.p, m)
            if not v:
                self.l = self.h = m
            elif (v > 0) == self.left_positive:
                self.l = m
            else:
                self.h = m


def screen(b, c, d, k):
    require(len(b) == len(c) == d + 1 and
            (b[0], c[0], c[1], b[-1]) == (k, 0, 1, 0) and
            min(b[:-1]) > 0 and min(c[1:]) > 0, "invalid quotient boundary")
    # Distance matrices of a DR graph are successive polynomials in A;
    # their span is invariant under A and contains I. Hence the distance
    # quotient has exactly the distinct adjacency eigenvalues, not merely
    # a selection of them.
    p, den = [[1]], [1]
    for i in range(d + 1):
        poll()
        a = k - b[i] - c[i]
        require(a >= 0, "negative intersection number")
        t = lin([0] + p[-1], 1, p[-1], -a)
        if i:
            t = lin(t, 1, p[-2], -b[i - 1] * c[i])
        p.append(t)
        if i < d:
            den.append(den[-1] * b[i])

    theta = SecondRoot(p, k)
    # u_i = p_i(theta)/den_i. Check every denominator before cancelling
    # positive factors; a pole is not treated as an infinite contraction.
    gap = [lin([den[i]], 1, p[i], -1) for i in range(d + 1)]
    for i in range(1, d + 1):
        poll()
        require(theta.sign(gap[i]) > 0, "nonpositive 1-u_i")
    # Strict reading: at least one endpoint must attain the maximum; it
    # need not attain it uniquely. Check ALL interior distances, starting
    # with those beyond d/2, without relying on the published reduction.
    for i in range(d - 2, 0, -1):
        poll()
        if all(theta.sign(lin(gap[j], i * i * den[i],
                              gap[i], -j * j * den[j])) > 0
               for j in (d - 1, d)):
            return i
    return None


# Independent graph-side verification. Only the fixed small graphs ever
# have an explicit edge list. No word space or subspace lattice is stored.
def small_graph(name):
    if name == "LineTutte12":
        base = small_graph("Tutte12")
        edges = [(v, w) for v in range(len(base)) for w in base[v] if v < w]
        inc = [[] for _ in base]
        for j, (v, w) in enumerate(edges):
            poll()
            inc[v].append(j)
            inc[w].append(j)
        return [(set(inc[v]) | set(inc[w])) - {j}
                for j, (v, w) in enumerate(edges)]

    n = {"Dodecahedron": 20, "BiggsSmith": 102, "Foster": 90, "Tutte12": 126}[name]
    adj = [set() for _ in range(n)]

    def edge(v, w):
        require(v != w, "loop in realization")
        adj[v].add(w)
        adj[w].add(v)

    if name == "Dodecahedron":
        for i in range(10):
            edge(i, (i + 1) % 10)
            edge(i, i + 10)
            edge(i + 10, 10 + (i + 2) % 10)
    elif name == "BiggsSmith":
        for i in range(17):
            poll()
            edge(68 + i, 85 + i)
            for r, step in enumerate((1, 4, 2, 8)):
                edge(17 * r + i, 17 * r + (i + step) % 17)
                edge(17 * r + i, 17 * (4 + r // 2) + i)
    else:
        shifts = ((17, -9, 37, -37, 9, -17) if name == "Foster" else
                  (17, 27, -13, -59, -35, 35, -11, 13, -53,
                   53, -27, 21, 57, 11, -21, -57, 59, -17))
        for i in range(n):
            poll()
            edge(i, (i + 1) % n)
            edge(i, (i + shifts[i % len(shifts)]) % n)
    return adj


def bits(x):
    while x:
        poll()
        b = x & -x
        yield b
        x -= b


def basis(vectors):
    # Canonical reduced bit basis over F_2.
    piv = {}
    for x in vectors:
        poll()
        for j in sorted(piv, reverse=True):
            if (x >> j) & 1:
                x ^= piv[j]
        if x:
            j = x.bit_length() - 1
            for h in piv:
                if (piv[h] >> j) & 1:
                    piv[h] ^= x
            piv[j] = x
    return tuple(piv[j] for j in sorted(piv))


def binary_model(f, m):
    # The base is the first coordinate m-space. For DG2, change of basis
    # preserving it is transitive at fixed (dimension, intersection dimension).
    # For the two polar graphs the corresponding assertion is Witt's extension
    # theorem: paired bases of the two maximal spaces have the same normal
    # form at fixed intersection dimension. Use the full isometry group.
    dg = f == "DG2"
    reps = []
    for r in ((m, m + 1) if dg else (m,)):
        for t in range(m + 1):
            off = m if dg else m + t
            reps.append(tuple(1 << j for j in range(t)) +
                        tuple(1 << (off + j) for j in range(r - t)))

    def key(v):
        return len(v), len(v) - len(basis(x >> m for x in v))

    def neighbors(v):
        r = len(v)
        if dg and r == m:
            # One nonzero quotient vector per one-dimensional extension.
            free = low(2 * m + 1) ^ sum(v)
            s = free
            while s:
                poll()
                yield basis(v + (s,))
                s = (s - 1) & free
            return
        for form in range(1, 1 << r):
            poll()
            j = (form & -form).bit_length() - 1
            x = v[j]
            h = tuple(z ^ (x if (form >> i) & 1 else 0)
                      for i, z in enumerate(v) if i != j)
            if dg:
                yield basis(h)
            else:
                # In h-perp/h the three lines are x, y, x+y. Only x
                # and y are singular for Q, but all three are isotropic.
                s = sum(z for i, z in enumerate(v) if (form >> i) & 1)
                y = ((s & low(m)) << m) | (s >> m)
                yield basis(h + (y,))
                if f == "Sp2":
                    yield basis(h + (x ^ y,))

    return reps, (m, m), key, neighbors


def orbit_model(g):
    # Representatives of *all* base-stabilizer orbits. The constructions
    # are vertex transitive (complement exchanges the two middle set levels,
    # duality the two Grassmann levels). For words use symbol/coordinate
    # permutations; for subsets permute inside and outside the base, and
    # identify complementary representatives only in the folded graphs.
    f, n = g[:2]
    if f in ("DG2", "Sp2", "Dp2"):
        return binary_model(f, n)
    if f == "C":
        return (range(n // 2 + 1), 0, lambda v: min(v, n - v),
                lambda v: ((v - 1) % n, (v + 1) % n))
    if f == "H":
        q = g[2]

        def neighbors(v):
            for i, x in enumerate(v):
                poll()
                for y in range(q):
                    if x != y:
                        yield v[:i] + (y,) + v[i + 1:]

        return (((1,) * j + (0,) * (n - j) for j in range(n + 1)),
                0, lambda v: n - v.count(0), neighbors)

    if f in ("FC", "HC"):
        mask = low(n)

        def neighbors(v):
            for i in range(n):
                poll()
                w = v ^ (1 << i)
                if f == "FC":
                    yield min(w, mask ^ w)
                else:
                    for j in range(i):
                        yield w ^ (1 << j)

        if f == "FC":
            return (map(low, range(n // 2 + 1)), 0,
                    lambda v: min(weight(v), n - weight(v)), neighbors)
        return map(low, range(0, n + 1, 2)), 0, weight, neighbors

    if f == "J":
        m = g[2]
    else:
        m, n = n, 2 * n + int(f != "FJ")
    base, mask = low(m), low(n)

    def key(v):
        out = weight(v & ~base)
        if f == "FJ":
            out = min(out, m - out)
        return weight(v), out

    def representatives():
        for size in ((m, m + 1) if f == "M" else (m,)):
            for inside in range(m + 1):
                out = size - inside
                if 0 <= out <= n - m and (f != "FJ" or 2 * out <= m):
                    yield low(inside) | (low(out) << m)

    def neighbors(v):
        free = mask ^ v
        if f == "O":
            for b in bits(free):
                yield free ^ b
        elif f == "M":
            for b in bits(free if weight(v) == m else v):
                yield v ^ b
        else:
            for a in bits(v):
                for b in bits(free):
                    w = v ^ a ^ b
                    yield min(w, mask ^ w) if f == "FJ" else w

    return representatives(), key(base), key, neighbors


def layer_rows(moves, root):
    # On a stabilizer quotient BFS gives actual shortest distances: the
    # base orbit is a singleton, and reachability in each ball is invariant
    # under the stabilizer, hence contains entire orbits.
    dist = {root: 0}
    queue = deque([root])
    while queue:
        poll()
        v = queue.popleft()
        for w in moves[v]:
            if w not in dist:
                dist[w] = dist[v] + 1
                queue.append(w)
    require(len(dist) == len(moves), "disconnected realization")
    rows = [None] * (1 + max(dist.values()))
    for v, i in dist.items():
        poll()
        row = [0, 0, 0]
        for w, count in moves[v].items():
            j = dist[w] - i
            require(-1 <= j <= 1, "invalid distance jump")
            row[j + 1] += count
        require(rows[i] is None or rows[i] == row, "nonregular distance layer")
        rows[i] = row
    return rows


def rebuild(g):
    if g[0] in SMALL:
        adj = small_graph(g[0])
        moves = [Counter(s) for s in adj]
        rows = layer_rows(moves, 0)
        for root in range(1, len(adj)):
            poll()
            require(layer_rows(moves, root) == rows, "root-dependent intersection counts")
        edges = [(v, w) for v, s in enumerate(adj) for w in sorted(s) if v < w]
        return rows, {"name": g[0], "vertices": len(adj), "undirected_edges": edges}

    reps, root, key, neighbors = orbit_model(g)
    moves = {}
    for v in reps:
        poll()
        t = key(v)
        require(t not in moves, "duplicate orbit representative")
        row = Counter()
        # Each generator streams distinct neighbors: coordinate changes,
        # exchanges, or distinct incident hyperplanes/extensions. Adjacency
        # is symmetric by the stated construction, including after folding.
        for w in neighbors(v):
            poll()
            require(w != v, "loop in orbit model")
            row[key(w)] += 1
        moves[t] = row
    return (layer_rows(moves, root),
            {"construction": g[0], "parameters": g[1:], "definition": DEFINITION[g[0]]})


def verify(g, b, c, i):
    rows, graph = rebuild(g)
    d, k = len(rows) - 1, sum(rows[0])
    require(d >= 1 and 1 <= i <= d - 2 and
            all(sum(r) == k for r in rows), "invalid realized diameter, index or degree")
    require(b == [r[2] for r in rows] and c == [r[0] for r in rows],
            "realization disagrees with screened array")

    # Independent spectral calculation: dense Faddeev-LeVerrier on the
    # graph-derived quotient, followed by Descartes counts on translates
    # of its characteristic polynomial. Descartes is exact for real-rooted
    # polynomials; zero Taylor coefficients are discarded.
    n = d + 1
    B = [[0] * n for _ in rows]
    for j, (cj, aj, bj) in enumerate(rows):
        B[j][j] = aj
        if j:
            B[j][j - 1] = cj
        if j < d:
            B[j][j + 1] = bj
    M = [[int(s == t) for t in range(n)] for s in range(n)]
    coeff = [1]
    for r in range(1, n + 1):
        poll()
        M = [[sum(B[s][u] * M[u][t] for u in range(n)) for t in range(n)]
             for s in range(n)]
        z, rem = divmod(-sum(M[s][s] for s in range(n)), r)
        require(rem == 0, "nonintegral characteristic coefficient")
        coeff.append(z)
        for s in range(n):
            M[s][s] += z
    derivatives = [coeff[::-1]]
    while len(derivatives[-1]) > 1:
        p = derivatives[-1]
        derivatives.append([j * p[j] for j in range(1, len(p))])

    l, h = F(-k), F(k)
    for _ in range(2048):
        poll()
        m = (l + h) / 2
        values = [ev(p, m) for p in derivatives]
        above = variations(values)
        if not values[0] and above == 1:
            l = h = m
        elif above >= 2:
            l = m
        else:
            h = m

        # Evaluate the defining recurrence and the ratios themselves with
        # rational enclosures, not the screening polynomials or sign tests.
        u = [(F(1), F(1)), (l / k, h / k)]
        for j in range(1, d):
            poll()
            cj, aj, bj = rows[j]
            v, w = mul_box((l - aj, h - aj), u[j])
            u.append(((v - cj * u[j - 1][1]) / bj,
                      (w - cj * u[j - 1][0]) / bj))
        if any(hi >= 1 for _, hi in u[1:]):
            require(l != h, "undefined or nonpositive verified denominator")
            continue
        ratios = [(j * j * (1 - u[1][1]) / (1 - u[j][0]),
                   j * j * (1 - u[1][0]) / (1 - u[j][1]))
                  for j in range(1, d + 1)]
        if ratios[i - 1][0] > max(ratios[-2][1], ratios[-1][1]):
            return {"graph": graph, "diameter": d, "degree": k, "i": i,
                    "b": b, "a": [r[1] for r in rows], "c": c}
        require(ratios[i - 1][1] > max(ratios[-2][0], ratios[-1][0]),
                "direct ratio comparison rejected candidate")
    raise ArithmeticError("independent enclosures did not separate the ratios")


def main():
    count, last, current = 0, None, None
    status, note, witness = "none_found", "", None
    verifying = False
    try:
        for d in range(5, 13):
            for k in range(2, 101):
                poll()
                for g in cases(d, k):
                    poll()
                    current = (d, k, g)
                    b, c = array(g, d)
                    i = screen(b, c, d, k)
                    if i is not None:
                        verifying = True
                        witness = verify(g, b, c, i)
                        status = "counterexample"
                        note = "The realized graph has a directly verified strict excess over both endpoint ratios."
                    count += 1
                    last = current
                    if witness is not None:
                        break
                if witness is not None:
                    break
            if witness is not None:
                break
        if witness is None:
            note = "No strict violation occurred in this selection of realized graphs."
    except Deadline:
        if verifying:
            status = "error"
            note = "The time budget expired during independent verification of " + str(current) + "."
        else:
            note = "The time budget expired before the next case was completed."
    except Exception as exc:
        status, witness = "error", None
        note = f"Search failed at {current}: {type(exc).__name__}: {exc}."

    checked = (
        f"First {count} completed instances of cases(d,k), increasing d=5..12 then "
        "k=2..100, generator order within each bin; cycle, Hamming, Johnson, "
        "folded cube, halved cube, folded Johnson, odd, middle levels, binary "
        "doubled Grassmann, binary plus-orthogonal and symplectic dual polar, "
        "Dodecahedron, Tutte12, LineTutte12, BiggsSmith and Foster; "
        f"last inclusive (diameter,degree,construction)={last}"
    )
    print(json.dumps({"status": status, "checked": checked, "witness": witness, "note": note},
                     separators=(",", ":"), allow_nan=False))


if __name__ == "__main__":
    main()
```
