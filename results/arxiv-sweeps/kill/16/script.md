```python
import sys
sys.dont_write_bytecode = True

import time
START = time.monotonic()

import itertools
import json
import signal


class Deadline(Exception):
    pass


def tick():
    if time.monotonic() - START >= 860:
        raise Deadline()


def alarm_handler(signum, frame):
    raise Deadline()


def vertices(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


pop = getattr(int, "bit_count", lambda x: bin(x).count("1"))


def canonical(g, remaining):
    """Exact colored-graph certificate; the two initial colors never mix."""
    def twins(v, w):
        return not ((g[v] ^ g[w]) & ~((1 << v) | (1 << w)))

    def visit(cells):
        tick()
        while True:
            masks = [sum(1 << v for v in c) for c in cells]
            refined = []
            for c in cells:
                buckets = {}
                for v in c:
                    s = tuple(pop(g[v] & m) for m in masks)
                    buckets.setdefault(s, []).append(v)
                refined.extend(buckets[s] for s in sorted(buckets))
            if len(refined) == len(cells):
                break
            cells = refined

        choices = [i for i, c in enumerate(cells)
                   if any(not twins(c[0], v) for v in c[1:])]
        if not choices:
            order = list(itertools.chain.from_iterable(cells))
            code = 0
            for v, w in itertools.combinations(order, 2):
                code = (code << 1) | ((g[v] >> w) & 1)
            return code

        i = min(choices, key=lambda j: len(cells[j]))
        reps = []
        best = None
        for v in cells[i]:
            if any(twins(v, w) for w in reps):
                continue
            reps.append(v)
            split = [[v], [w for w in cells[i] if w != v]]
            code = visit(cells[:i] + split + cells[i + 1:])
            if best is None or code < best:
                best = code
        return best

    full = (1 << len(g)) - 1
    cells = [list(vertices(m)) for m in (full ^ remaining, remaining) if m]
    return pop(remaining), visit(cells)


def regular_graphs(n, k):
    # Edges still to be decided lie entirely inside remaining. Thus isomorphic
    # colored partial graphs have isomorphic sets of completions.
    seen = set()

    def visit(g, remaining):
        tick()
        r = [v for v in vertices(remaining) if pop(g[v]) < k]
        if any(k - pop(g[v]) >= len(r) for v in r):
            return
        remaining = sum(1 << v for v in r)
        key = canonical(g, remaining)
        if key in seen:
            return
        seen.add(key)
        if not r:
            yield g
            return

        u = max(r, key=lambda v: pop(g[v]))
        r.remove(u)
        last = {}
        pred = {}
        for v in r:
            pred[v] = last.get(g[v], v)
            last[g[v]] = v
        for nbrs in itertools.combinations(r, k - pop(g[u])):
            # Within a group with identical past neighbors, a prefix suffices.
            if any(pred[v] not in nbrs for v in nbrs):
                continue
            h = list(g)
            for v in nbrs:
                h[u] |= 1 << v
                h[v] |= 1 << u
            yield from visit(tuple(h), remaining ^ (1 << u))

    yield from visit((0,) * n, (1 << n) - 1)


def connected(g):
    reached = frontier = 1
    while frontier:
        nxt = 0
        for v in vertices(frontier):
            nxt |= g[v]
        frontier = nxt & ~reached
        reached |= frontier
    return pop(reached) == len(g)


def partitions(mask, size):
    if not mask:
        yield ()
        return
    first = mask & -mask
    for extra in itertools.combinations(vertices(mask ^ first), size - 1):
        cell = first | sum(1 << v for v in extra)
        for tail in partitions(mask ^ cell, size):
            yield (cell,) + tail


def has_grid(g):
    n = len(g)

    def equitable(part):
        for cell in part:
            it = iter(vertices(cell))
            first = next(it)
            counts = tuple(pop(g[first] & t) for t in part)
            if any(tuple(pop(g[v] & t) for t in part) != counts for v in it):
                return False
        return True

    for a in range(2, n):
        b, rem = divmod(n, a)
        if rem or a > b:
            continue
        tick()
        full = (1 << n) - 1
        ps = [p for p in partitions(full, b) if equitable(p)]
        if ps:
            for q in partitions(full, a):
                if equitable(q) and any(all(pop(s & t) == 1 for s in p for t in q)
                                        for p in ps):
                    return True
    return False


def horner(coeffs, x, zero):
    v = zero
    for c in coeffs:
        v = v * x + c
    return v


def quotient_coeffs(m, t, one):
    # Synthetic division of monic m(z) by z-t, highest coefficient first.
    c = [one]
    for v in m[1:-1]:
        c.append(c[-1] * t + v)
    return c


def modular_obstruction(f, m, powers, nbr, k):
    # A column u of (m(z)/(z-t))(A) belongs to V_t at a root t.
    # For a valid first space, y=(A-kI)(A-tI)(u*u) is zero or lies in V_2.
    # Every 2x2 minor of [y,Ay] must therefore vanish modulo f over Q.
    # A nonzero minor at ANY modular root disproves this polynomial identity:
    # f is monic integral. A zero modular minor is never used as proof.
    n = len(nbr)
    fc = list(map(int, f.all_coeffs()))
    for p in (11, 13, 17, 19, 23, 29, 31):
        tick()
        for t in range(p):
            if horner(fc, t, 0) % p:
                continue
            coeff = [c % p for c in reversed(quotient_coeffs(m, t, 1))]
            for col in range(min(2, n)):
                u = [sum(c * h[i*n + col] for c, h in zip(coeff, powers)) % p
                     for i in range(n)]
                w = [v*v % p for v in u]
                x = [(sum(w[j] for j in nbr[i]) - t*w[i]) % p for i in range(n)]
                y = [(sum(x[j] for j in nbr[i]) - k*x[i]) % p for i in range(n)]
                s = next((i for i in range(n) if y[i]), None)
                if s is not None:
                    ay = [sum(y[j] for j in row) % p for row in nbr]
                    if any((ay[i]*y[s] - ay[s]*y[i]) % p for i in range(n)):
                        return True
    return False


def field(f):
    if f.degree() == 1:
        return QQ, QQ.convert(-f.TC())
    # Explicit minimal polynomial: arithmetic is in QQ[t]/f, without
    # numerical eigenvalues. All roots of f are real by symmetry of A.
    root = CRootOf(f, 0, radicals=False)
    K = QQ.algebraic_field((f, root))
    return K, K.unit


def dm(rows, K):
    return DomainMatrix(rows, (len(rows), len(rows[0])), K)


def ordering(f, m, powers, adj, k):
    K, t = field(f)
    z, one = K.zero, K.one
    n = len(adj)
    mc = [K.convert(c) for c in m]
    table = {v: K.convert(v) for h in powers for v in set(h)}

    def projector(lam):
        b = quotient_coeffs(mc, lam, one)
        den = horner(b, lam, z)
        coeff = [c / den for c in reversed(b)]
        vals = [sum((c * table[v] for c, v in zip(coeff, vs) if v), z)
                for vs in zip(*powers)]
        return [vals[i*n:(i+1)*n] for i in range(n)]

    E = projector(t)
    inv_n = one / K.convert(n)
    R = dm([[(one if i == j else z) - inv_n - E[i][j] for j in range(n)]
            for i in range(n)], K)
    A = dm([[K.convert(v) for v in row] for row in adj], K)
    base = [[one + v for v in row] for row in E]
    order = [K.convert(k), t]

    # J+E is a Gram matrix for the constant feature and first-space
    # features. Its entrywise i-th power has column span precisely S_i,
    # by the tensor-power Gram identity. R projects off the previous S.
    for i in range(2, len(powers)):
        tick()
        H = dm([[v**i for v in row] for row in base], K)
        D = R * H * R
        ad = (A * D).to_list()
        d = D.to_list()
        tr = sum((d[j][j] for j in range(n)), z)
        if not tr:
            return None
        lam = sum((ad[j][j] for j in range(n)), z) / tr
        if lam in order or horner(mc, lam, z):
            return None
        if any(ad[r][s] != lam*d[r][s] for r in range(n) for s in range(n)):
            return None
        E = projector(lam)
        if K.convert(D.rank()) != sum((E[j][j] for j in range(n)), z):
            return None
        order.append(lam)
        R = R - dm(E, K)

    def encode(v):
        coeffs = [v] if K == QQ else v.to_list()
        return [str(QQ.to_sympy(c)) for c in coeffs] or ["0"]

    return [encode(v) for v in order]


def basis_pair(powers):
    F = Matrix.hstack(*(Matrix(h) for h in powers))
    piv = list(F.T.rref()[1])
    inverse = F.extract(piv, range(F.cols)).inv()
    for i, j in itertools.combinations_with_replacement(range(F.cols), 2):
        tick()
        h = Matrix([a*b for a, b in zip(powers[i], powers[j])])
        if F * (inverse * h.extract(piv, [0])) != h:
            return [i, j]
    raise ArithmeticError("No basis-product witness for the claimed nonclosure")


def candidate(g, k):
    nbr = [tuple(vertices(row)) for row in g]
    n = len(g)
    adj = [[(row >> j) & 1 for j in range(n)] for row in g]
    cp = Poly.from_list(Matrix(adj).charpoly().all_coeffs(), X, domain=ZZ)
    minimal = cp.sqf_part()  # A is real symmetric.
    m = list(map(int, minimal.all_coeffs()))
    powers = [[int(i == j) for i in range(n) for j in range(n)]]
    for _ in range(1, minimal.degree()):
        h = powers[-1]
        powers.append([sum(h[v*n+j] for v in row) for row in nbr for j in range(n)])

    # M is contained in the space constant on these entry-signature classes.
    # At equal dimension it is that entire space, hence Schur closed.
    # Conversely a Schur-closed M contains all class indicators by polynomial
    # interpolation, since connected regularity puts the Schur unit J in M.
    if len(set(zip(*powers))) == len(powers) or has_grid(g):
        return None

    factors = [h for h, _ in minimal.factor_list()[1]]
    for f in factors:
        tick()
        if f.degree() == 1 and f.eval(k) == 0:
            continue
        # Each product span is defined over Q(t). On each successive
        # quotient A acts by a scalar, so every eigenvalue belongs to Q(t).
        if any(f.degree() % h.degree() for h in factors):
            continue
        if modular_obstruction(f, m, powers, nbr, k):
            continue
        order = ordering(f, m, powers, adj, k)
        if order is not None:
            return {
                "adjacency_matrix": adj,
                "theta_monic_polynomial_high_to_low": list(map(int, f.all_coeffs())),
                "theta_real_root_index_zero_based": 0,
                "ordered_eigenvalues_in_theta_high_to_low": order,
                "hadamard_power_pair": basis_pair(powers),
                "qualifying_partition_pairs": 0,
            }
    return None


def verify(w):
    # Independent definition-level checks on the serialized witness.
    a = w["adjacency_matrix"]
    n = len(a)
    A = Matrix(a)
    if A.shape != (n, n) or A != A.T or any(v not in (0, 1) for v in A):
        return False
    k = sum(a[0])
    if any(a[i][i] or sum(a[i]) != k for i in range(n)):
        return False
    reachable = {0}
    for _ in range(n):
        reachable |= {j for i in reachable for j in range(n) if a[i][j]}
    if len(reachable) != n:
        return False

    f = Poly.from_list(w["theta_monic_polynomial_high_to_low"], X, domain=ZZ)
    if f.LC() != 1 or not f.is_irreducible or w["theta_real_root_index_zero_based"] != 0:
        return False
    K, t = field(f)
    order = [horner([K.from_sympy(Rational(c)) for c in cs], t, K.zero)
             for cs in w["ordered_eigenvalues_in_theta_high_to_low"]]
    if len(order) < 2 or order[:2] != [K.convert(k), t]:
        return False

    i, j = w["hadamard_power_pair"]
    if not 0 <= i <= j < len(order):
        return False
    F = Matrix.hstack(*[(A**s).reshape(n*n, 1) for s in range(n)])
    h = (A**i).multiply_elementwise(A**j).reshape(n*n, 1)
    if F.row_join(h).rank() != F.rank() + 1:
        return False

    target = []
    previous = [[K.one] * n]
    first = None
    for i, lam in enumerate(order):
        tick()
        if lam in order[:i]:
            return False
        rows = [[K.convert(a[r][s]) - (lam if r == s else K.zero)
                 for s in range(n)] for r in range(n)]
        eig = dm(rows, K).nullspace().to_list()
        if not eig:
            return False
        target.extend(eig)
        if i == 1:
            first = eig
        products = list(previous)
        if i:
            products.extend([x*y for x, y in zip(u, v)] for u in first for v in previous)
        if dm(products, K).rank() != len(target):
            return False
        if dm(products + target, K).rank() != len(target):
            return False
        previous = list(target)
    if len(target) != n:
        return False

    def equitable(cells):
        for source in cells:
            for dest in cells:
                if len({sum(a[v][u] for u in dest) for v in source}) != 1:
                    return False
        return True

    # Every grid can put vertex 0 in its top-left corner by reordering cells.
    for r in range(2, n):
        c, rem = divmod(n, r)
        if rem or r > c:
            continue
        for tail in itertools.permutations(range(1, n)):
            tick()
            perm = (0,) + tail
            grid = [perm[s:s+c] for s in range(0, n, c)]
            if equitable(grid) and equitable(list(zip(*grid))):
                return False
    return w["qualifying_partition_pairs"] == 0


def main():
    global QQ, ZZ, X, Matrix, Poly, Rational, CRootOf, DomainMatrix
    jobs = sorted(((n, k) for n in range(2, 12) for k in range(1, n)
                   if n*k % 2 == 0), key=lambda p: (p[0], min(p[1], p[0]-1-p[1]), p[1]))
    finished = count = 0
    current = witness = None
    armed = False
    status = "none_found"
    note = "The bounded search exhausted its graph range."
    try:
        # Soft monotonic deadline plus a separate interrupt for library calls.
        if hasattr(signal, "setitimer") and hasattr(signal, "ITIMER_REAL"):
            signal.signal(signal.SIGALRM, alarm_handler)
            signal.setitimer(signal.ITIMER_REAL, max(0.01, 875 - (time.monotonic() - START)))
            armed = True
        from sympy import QQ, ZZ, Matrix, Poly, Rational, CRootOf, Symbol
        from sympy.polys.matrices import DomainMatrix
        X = Symbol("x")

        for n, k in jobs:
            current, count = (n, k), 0
            low = min(k, n-1-k)
            for g in regular_graphs(n, low):
                tick()
                if k != low:
                    full = (1 << n) - 1
                    g = tuple(full ^ (1 << i) ^ row for i, row in enumerate(g))
                if not connected(g):
                    continue
                w = candidate(g, k)
                if w is not None:
                    if not verify(w):
                        raise ArithmeticError("Independent witness verification failed")
                    witness, status = w, "counterexample"
                    note = "The graph passed independent direct verification of every refuting condition."
                    count += 1
                    break
                count += 1
            if witness is not None:
                break
            finished += 1
            current = None
    except Deadline:
        note = "The wall-time guard stopped the search without a verified counterexample."
    except Exception as exc:
        status, witness = "error", None
        note = "Search error ({}): {}.".format(type(exc).__name__, " ".join(str(exc).split()))
    finally:
        if armed:
            signal.setitimer(signal.ITIMER_REAL, 0)

    checked = ("Connected simple regular graphs up to isomorphism; jobs (n,k) with "
               "2<=n<=11, 1<=k<n, n*k even, sorted by (n,min(k,n-1-k),k): "
               f"all classes in the first {finished} of {len(jobs)} jobs")
    if current is not None:
        checked += (f"; additionally the first {count} connected classes in the script's "
                    f"deterministic generation order for (n,k)={current}")
    print(json.dumps(dict(status=status, checked=checked, witness=witness, note=note)))


if __name__ == "__main__":
    main()
```
