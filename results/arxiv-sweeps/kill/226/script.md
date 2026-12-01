```python
import time

START = time.monotonic()
HARD_STOP = START + 875
deadline = START + 795  # Reserve wall time for independent verification.

import json
from collections import Counter, OrderedDict
from fractions import Fraction
from itertools import combinations, product
from math import comb, factorial, gcd, lcm


class TimeLimit(Exception):
    pass


class SpaceLimit(Exception):
    pass


class Hit(Exception):
    def __init__(self, graphs, model, h, valley):
        self.graphs, self.model, self.h, self.valley = graphs, model, h, valley


def tick():
    if time.monotonic() >= deadline:
        raise TimeLimit


# A graph is (vertex_count, tuple of (smaller endpoint, larger endpoint,
# multiplicity)). All examples are over Q. Loops have no term in any X_v;
# isolated vertices add only a scalar. We need not add either to a witness.
# Strict reading: ONE series for the whole graph, including disconnected
# graphs. Testing specializations over Q can refute, but not prove, the claim.
MODELS = (
    ("linear",), ("power", 2), ("exp",), ("inverse_quad",),
    ("power", 4), ("intersection", 1, 0), ("reciprocal_quad",),
    ("power", 6), ("intersection", -1, 1), ("power", 8),
) + tuple(("jet", b, c) for b in (-1, 0, 1, 2) for c in (-1, 0, 1, 2))


def coefficients(model, n):
    """Ordinary Taylor coefficients; only the jet through vertex degree matters."""
    a = [Fraction(0)] * (n + 1)
    a[1] = Fraction(1)
    kind = model[0]
    if kind == "power":
        if model[1] <= n:
            a[model[1]] = Fraction(1)
    elif kind == "jet":
        for i, v in enumerate((1, model[1], model[2]), 2):
            if i <= n:
                a[i] = Fraction(v)
    elif kind == "intersection":
        # s = u + b*u^3 + c*u^5, f = s + s^2. In odd coordinate s,
        # both the quartic and sextic coefficients of the even part vanish.
        # These are simultaneous cancellations, not generic parameter samples.
        s = ((1, 1), (3, model[1]), (5, model[2]))
        for i, b in s:
            if i <= n:
                a[i] = Fraction(b)
        for i, b in s:
            for j, c in s:
                if i + j <= n:
                    a[i + j] += b * c
    elif kind == "exp":
        for i in range(1, n + 1):
            tick()
            a[i] = Fraction(1, factorial(i))  # exp(u)-1
    elif kind == "inverse_quad":
        for i in range(1, n + 1):
            tick()
            a[i] = Fraction((-1) ** (i - 1) * comb(2 * i - 2, i - 1), i)
    elif kind == "reciprocal_quad":
        for i in range(2, n + 1):
            tick()
            a[i] = a[i - 1] + a[i - 2]  # u/(1-u-u^2)
    elif kind != "linear":
        raise ValueError("unknown series")
    return tuple(a)


def valley(h):
    # A strict fall followed by a strict rise, not failure of log-concavity.
    fall = None
    for i in range(len(h) - 1):
        tick()
        if h[i] > h[i + 1] and fall is None:
            fall = i
        elif h[i] < h[i + 1] and fall is not None:
            return fall, i
    return None


def differences(a):
    prev = 0
    out = []
    for i, v in enumerate(a):
        tick()
        if v != prev:
            out.append((i, v - prev))
        prev = v
    out.append((len(a), -prev))
    return out


def convolution(a, b):
    # Multiply first differences, then take two prefix sums. Particularly
    # cheap on long plateaus. No Cartesian product is stored.
    out = [0] * (len(a) + len(b) - 1)
    db = differences(b)
    for i, x in differences(a):
        tick()
        for j, y in db:
            tick()
            if i + j >= len(out):
                break
            out[i + j] += x * y
    v = w = 0
    for i, x in enumerate(out):
        tick()
        v += x
        w += v
        out[i] = w
    return tuple(out)


counts = {"bundle": 0, "graph": 0, "pair": 0}
banks = {}
BANK_SIZE = 12


def submit(phase, graph, model, h):
    bad = valley(h)
    counts[phase] += 1
    if bad is not None:
        raise Hit((graph,), model, h, bad)

    # Component tensor products have the total-degree filtration: a tensor
    # of adapted basis elements has weight the sum of their first degrees.
    bank = banks.setdefault(model, OrderedDict())
    if h in bank:
        return
    for other in (None, *bank):
        tick()
        k, g = (h, graph) if other is None else (other, bank[other])
        paired = convolution(h, k)
        bad = valley(paired)
        counts["pair"] += 1
        if bad is not None:
            raise Hit((graph, g), model, paired, bad)
    if len(bank) == BANK_SIZE:
        bank.popitem(last=False)
    bank[h] = graph


def cheap_sweep():
    # Beyond small graph tables: up to 160 parallel edges. If q is even,
    # f(y), f(-y) linearly span y, y^q. The powers 1,...,y^m are independent
    # (different squarefree degrees), and y^(m+1)=0. Thus the first filtration
    # degree of y^i is exactly the minimum number of coins 1,q summing to i.
    for m in range(2, 161):
        tick()
        graph = (2, ((0, 1, m),))
        for q in range(2, m + 1, 2):
            tick()
            h = [0] * (m + 1)
            for i in range(m + 1):
                tick()
                h[i // q + i % q] += 1
            while not h[-1]:
                tick()
                h.pop()
            submit("bundle", graph, ("power", q), tuple(h))


def profiles(rem, low=2, used=0, prefix=()):
    """Multiplicities r with product(r+1) fixed; no stored partition table."""
    tick()
    if rem == 1:
        if used <= 10 or all(r == 1 for r in prefix):
            yield prefix
        return
    for f in range(low, min(rem, 13 - used) + 1):
        tick()
        if rem % f == 0:
            yield from profiles(rem // f, f, used + f - 1, prefix + (f - 1,))


def assignments(profile):
    left = Counter(profile)
    word = []

    def walk():
        tick()
        if len(word) == len(profile):
            yield tuple(word)
            return
        for r in left:
            tick()
            if left[r]:
                left[r] -= 1
                word.append(r)
                yield from walk()
                word.pop()
                left[r] += 1

    yield from walk()


def canonical_connected(n, bundles):
    mat = [[0] * n for _ in range(n)]
    for u, v, r in bundles:
        mat[u][v] = mat[v][u] = r
    deg = list(map(sum, mat))
    if not deg[-1] or deg != sorted(deg, reverse=True):
        return False
    seen, todo = {0}, [0]
    while todo:
        tick()
        for v, r in enumerate(mat[todo.pop()]):
            if r and v not in seen:
                seen.add(v)
                todo.append(v)
    if len(seen) != n:
        return False

    # Among orders with descending weighted degrees, keep the least lower
    # triangle, row by row. Compare prefixes; never collect permutations.
    def smaller(order, mask):
        tick()
        k = len(order)
        if k == n:
            return False
        for v in range(n):
            tick()
            if mask & (1 << v) or deg[v] != deg[k]:
                continue
            row = tuple(mat[v][w] for w in order)
            ref = tuple(mat[k][:k])
            if row < ref:
                return True  # Any degree-compatible completion works.
            if row == ref and smaller(order + (v,), mask | (1 << v)):
                return True
        return False

    return not smaller((), 0)


def graphs():
    yield (1, ())
    # The compressed polynomial workspace has dimension D=product(r+1).
    # Order by D, not just edge count: thick parallel bundles can be cheap.
    for dim in range(2, 4097):
        tick()
        for profile in profiles(dim):
            tick()
            t = len(profile)
            max_n = 7 if profile[-1] == 1 else 6
            for n in range(2, min(t + 1, max_n) + 1):
                tick()
                if n * (n - 1) // 2 < t:
                    continue
                edges = tuple(combinations(range(n), 2))  # at most 21
                for support in combinations(edges, t):
                    tick()
                    for weights in assignments(profile):
                        tick()
                        bs = tuple((u, v, r) for (u, v), r in zip(support, weights))
                        if canonical_connected(n, bs):
                            yield (n, bs)


ENTRY_LIMIT = 240000
BIT_LIMIT = 8192


def add(row, i, v):
    v += row.get(i, 0)
    if v:
        row[i] = v
    else:
        row.pop(i, None)


def primitive(row):
    g = 0
    for x in row.values():
        tick()
        g = gcd(g, x)
        if g == 1:
            break
    for i, x in row.items():
        tick()
        if g > 1:
            x //= g
            row[i] = x
        if x.bit_length() > BIT_LIMIT:
            raise SpaceLimit


def layout(graph):
    n, bs = graph
    moves = [[] for _ in range(n)]
    degrees = [0] * n
    stride = 1
    for u, v, r in bs:
        tick()
        moves[u].append((stride, r + 1, 1))
        moves[v].append((stride, r + 1, -1))
        degrees[u] += r
        degrees[v] += r
        stride *= r + 1
    return moves, degrees, stride


def linear_step(row, moves):
    out = {}
    for i, x in row.items():
        tick()
        for stride, radix, sign in moves:
            if (i // stride) % radix < radix - 1:
                add(out, i + stride, sign * x)
    return out


def apply_generator(row, moves, coeff):
    # Ordinary monomials in y_b=sum of edge variables in bundle b, with
    # y_b^(r_b+1)=0. These monomials have disjoint squarefree supports and
    # nonzero factorial factors in characteristic zero, so compression is exact.
    q = {}
    for c in reversed(coeff):
        tick()
        q = linear_step(q, moves)
        if c:
            for i, x in row.items():
                tick()
                add(q, i, c * x)
    return linear_step(q, moves)


def rank_hilbert(graph, data, jet):
    moves, degrees, ambient = data
    generators = []
    for mv, degree in zip(moves, degrees):
        tick()
        a = list(jet[1:degree + 1])
        while a and not a[-1]:
            tick()
            a.pop()
        if a:
            den = lcm(*(x.denominator for x in a))
            generators.append((mv, tuple(int(x * den) for x in a)))

    first = {0: 1}
    basis, front, h, cells = {0: first}, [first], [1], 1
    for _ in range(sum(r for _, _, r in graph[1])):
        tick()
        nxt = []
        for p in front:
            tick()
            for mv, coeff in generators:
                tick()
                q = apply_generator(p, mv, coeff)
                while q:
                    tick()
                    i = min(q)
                    s = basis.get(i)
                    if s is None:
                        primitive(q)
                        cells += len(q)
                        if cells > ENTRY_LIMIT:
                            raise SpaceLimit
                        basis[i] = q
                        nxt.append(q)
                        break
                    g = gcd(q[i], s[i])
                    a, b = s[i] // g, q[i] // g
                    if a != 1:
                        for k in q:
                            tick()
                            q[k] *= a
                    for k, x in s.items():
                        tick()
                        add(q, k, -b * x)
                    primitive(q)
        if not nxt:
            break
        h.append(len(nxt))
        if len(basis) == ambient:
            break
        # F_d = F_(d-1) + span(nxt); products of the older part already
        # lie in F_d. Reduced rows, not just original words, can be extended.
        front = nxt
    return tuple(h)


def rank_sweep():
    for graph in graphs():
        tick()
        data = layout(graph)
        degree = max(1, max(data[1]))
        local = {}  # At most len(MODELS) jets; discarded for the next graph.
        for model in MODELS:
            tick()
            jet = coefficients(model, degree)
            if jet not in local:
                local[jet] = rank_hilbert(graph, data, jet)
            submit("graph", graph, model, local[jet])


# Independent verifier. Work with coefficients of individual squarefree
# edge subsets (one representative per parallel-edge symmetry orbit).
# Extend actual vertex-generator products, not reduced polynomials. Use
# rational Gaussian elimination with the opposite pivot order.
def direct_component(vertices, bundles, f, upto):
    caps = tuple(r for _, _, r in bundles)
    zero = (0,) * len(caps)
    derivatives = tuple(factorial(i) * x for i, x in enumerate(f))
    incidence = []
    for v in vertices:
        tick()
        incidence.append(tuple((i, 1 if v == a else -1)
                               for i, (a, b, _) in enumerate(bundles)
                               if v == a or v == b))

    def extend(word, inc):
        out = {}
        # Stream subset counts, never edge subsets or product catalogues.
        for beta in product(*(range(caps[i] + 1) for i, _ in inc)):
            tick()
            k = sum(beta)
            if not k or not derivatives[k]:
                continue
            c = derivatives[k]
            active = []
            for (i, sign), b in zip(inc, beta):
                if b:
                    active.append((i, b))
                    if sign < 0 and b % 2:
                        c = -c
            for alpha, x in word.items():
                tick()
                target = list(alpha)
                ways = 1
                for i, b in active:
                    target[i] += b
                    if target[i] > caps[i]:
                        break
                    # Choose which edges of this particular target subset
                    # came from the generator rather than the old word.
                    ways *= comb(target[i], b)
                else:
                    key = tuple(target)
                    val = out.get(key, 0) + ways * c * x
                    if val:
                        out[key] = val
                    else:
                        out.pop(key, None)
        return out

    one = {zero: Fraction(1)}
    pivots, words, ranks, cells = {zero: one}, [one], [1], 2
    for _ in range(min(upto, sum(caps))):
        tick()
        following = []
        for word in words:
            tick()
            for inc in incidence:
                tick()
                raw = extend(word, inc)
                r = raw.copy()
                while r:
                    tick()
                    key = max(r)
                    c = r[key]
                    if key not in pivots:
                        cells += len(r) + len(raw)
                        if cells > ENTRY_LIMIT:
                            raise SpaceLimit
                        for z in r:
                            tick()
                            r[z] /= c
                            if max(r[z].numerator.bit_length(),
                                   r[z].denominator.bit_length()) > BIT_LIMIT:
                                raise SpaceLimit
                        pivots[key] = r
                        following.append(raw)
                        break
                    for z, x in pivots[key].items():
                        tick()
                        val = r.get(z, 0) - c * x
                        if val:
                            if max(val.numerator.bit_length(),
                                   val.denominator.bit_length()) > 2 * BIT_LIMIT:
                                raise SpaceLimit
                            r[z] = val
                        else:
                            r.pop(z, None)
        ranks.append(len(pivots))
        if not following:
            break
        words = following
    return ranks + [ranks[-1]] * (upto + 1 - len(ranks))


def verify(hit):
    n, edges = 0, []
    for size, bs in hit.graphs:
        tick()
        for u, v, r in bs:
            tick()
            if not (0 <= u < v < size and r >= 1):
                raise ValueError("invalid graph encoding")
            edges.extend([(u + n, v + n)] * r)
        n += size

    neighbors = [set() for _ in range(n)]
    degree = [0] * n
    multiplicity = Counter()
    for u, v in edges:
        tick()
        neighbors[u].add(v)
        neighbors[v].add(u)
        degree[u] += 1
        degree[v] += 1
        multiplicity[u, v] += 1
    f = coefficients(hit.model, max(1, max(degree)))
    if f[0] != 0 or f[1] == 0:
        raise ValueError("invalid witness series")

    i, j = hit.valley
    upto = j + 1
    ranks = [1] * (upto + 1)  # Just the empty product before any components.
    visited = set()
    for root in range(n):
        tick()
        if root in visited:
            continue
        component, todo = {root}, [root]
        while todo:
            tick()
            for v in neighbors[todo.pop()]:
                if v not in component:
                    component.add(v)
                    todo.append(v)
        visited.update(component)
        bs = tuple((a, b, r) for (a, b), r in sorted(multiplicity.items())
                   if a in component)
        local = direct_component(sorted(component), bs, f, upto)

        # Direct rank count for the definition on disjoint variables: take
        # the independent actual products selected at each degree k locally.
        # Each pairs independently with an earlier-component basis for F_(d-k).
        # They span since every vertex word splits into component words.
        new = []
        for d in range(upto + 1):
            tick()
            total = 0
            for k in range(d + 1):
                tick()
                total += (local[k] - (local[k - 1] if k else 0)) * ranks[d - k]
            new.append(total)
        ranks = new

    h = []
    for d, r in enumerate(ranks):
        tick()
        h.append(r - (ranks[d - 1] if d else 0))
    if (tuple(h) != hit.h[:upto + 1] or not 0 <= i < j
            or not (h[i] > h[i + 1] and h[j] < h[j + 1])):
        raise ArithmeticError("independent rank verification disagreed")
    return {
        "field": "Q", "vertex_count": n, "edges": edges,
        "orientation": "first endpoint to second",
        "f_polynomial_coefficients_low_to_high_num_den":
            [[x.numerator, x.denominator] for x in f],
        "dim_F_minus_1": 0, "dim_F_from_0": ranks,
        "strict_fall_at": i, "later_strict_rise_at": j,
    }


def main():
    global deadline
    status, witness, verifying = "none_found", None, False
    note = "The scheduled exact search finished without a valley."
    try:
        try:
            cheap_sweep()
            rank_sweep()
        except Hit as hit:
            verifying = True
            deadline = HARD_STOP
            witness = verify(hit)
            status = "counterexample"
            note = "Independently computed rational filtration ranks verify both strict inequalities."
    except (TimeLimit, SpaceLimit) as exc:
        limit = "time budget" if isinstance(exc, TimeLimit) else "workspace cap"
        if verifying:
            status = "error"
            note = "Independent verification reached its " + limit + " before certifying the candidate."
        else:
            note = "The exact search reached its " + limit + " without finding a valley in the completed trials."
    except Exception as exc:
        status = "error"
        note = "The computation stopped with " + type(exc).__name__ + ": " + str(exc)[:160] + "."

    # Deterministic prefixes, not a claim that the last graph size was
    # exhausted. Counters advance only after an entire valley test completes.
    checked = (
        f"First {counts['bundle']} (m,q) in increasing m=2..160, then even q=2..m, "
        f"on two vertices with m parallel edges and f=u+u^q; first {counts['graph']} "
        "trials of graphs() in emitted order crossed with MODELS in listed order "
        "(one isolated vertex, then connected simple n<=7,m<=12 and connected "
        "loopless nonsimple n<=6,m<=10 by increasing product of multiplicities plus one "
        "per bundle, i.e. D=prod_b(r_b+1)); "
        f"first {counts['pair']} interleaved disjoint-union trials from submit(), "
        "self then oldest-to-newest distinct tuple in the same model's 12-entry "
        "FIFO bank on each tuple miss; no interrupted trial counted"
    )
    print(json.dumps({"status": status, "checked": checked,
                      "witness": witness, "note": note}, separators=(",", ":")))


if __name__ == "__main__":
    main()
```
