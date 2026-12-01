```python
import sys
sys.dont_write_bytecode = True

import time
START = time.monotonic()
DEADLINE = START + 845  # Reserve time for independent witness verification.

import itertools
import json
import math
from functools import lru_cache


class TimeUp(Exception):
    pass


def poll():
    if time.monotonic() >= DEADLINE:
        raise TimeUp()


pop = getattr(int, "bit_count", lambda x: bin(x).count("1"))
PAIRS = {
    n: [(i, j) for j in range(n) for i in range(j)]
    for n in range(2, 8)
}


def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit
        mask ^= bit


def graph_edges(n, code):
    return [e for k, e in enumerate(PAIRS[n]) if code & (1 << k)]


def canonical(n, code, pairbit):
    edges = graph_edges(n, code)
    deg = [0] * n
    for u, v in edges:
        deg[u] += 1
        deg[v] += 1
    cells = [[v for v in range(n) if deg[v] == d] for d in sorted(set(deg))]
    label = [0] * n
    best = None
    for blocks in itertools.product(*(itertools.permutations(c) for c in cells)):
        for i, v in enumerate(itertools.chain.from_iterable(blocks)):
            label[v] = i
        value = sum(pairbit[label[u]][label[v]] for u, v in edges)
        if best is None or value < best:
            best = value
    return best


def bipartite(n, code):
    adj = [[] for _ in range(n)]
    for u, v in graph_edges(n, code):
        adj[u].append(v)
        adj[v].append(u)
    color = [-1] * n
    color[0] = 0
    stack = [0]
    while stack:
        u = stack.pop()
        for v in adj[u]:
            if color[v] == color[u]:
                return False
            if color[v] == -1:
                color[v] = 1 - color[u]
                stack.append(v)
    return True


def catalogue():
    # A leaf of a spanning tree can be deleted without losing connectivity.
    previous = {0}
    result = []
    for n in range(2, 8):
        pairbit = [[0] * n for _ in range(n)]
        for k, (u, v) in enumerate(PAIRS[n]):
            pairbit[u][v] = pairbit[v][u] = 1 << k
        shift = (n - 1) * (n - 2) // 2
        current = set()
        for old in previous:
            for neighbors in range(1, 1 << (n - 1)):
                poll()
                code = old | (neighbors << shift)
                if pop(code) <= 12:
                    current.add(canonical(n, code, pairbit))
        if n >= 3:
            result.extend((pop(c), int(bipartite(n, c)), n, c) for c in current)
        previous = current
    return sorted(result)


def inequalities(n, edges):
    ends = [(1 << u) | (1 << v) for u, v in edges]
    raw = set()
    for v in range(n):
        mask = sum(1 << i for i, e in enumerate(ends) if e & (1 << v))
        raw.add((mask, 1))
    for s in range(1 << n):
        size = pop(s)
        if size >= 3 and size % 2:
            mask = sum(1 << i for i, e in enumerate(ends) if (s & e) == e)
            raw.add((mask, size // 2))

    # Nonnegativity lets us discard a row covered by rows whose total
    # right-hand side is no larger. All unpruned odd-set rows are retained.
    kept = []

    def covered(mask, budget):
        if not mask:
            return True
        first = mask & -mask
        return any(cost <= budget and (r & first)
                   and covered(mask & ~r, budget - cost)
                   for r, cost in kept)

    for mask, cost in sorted(raw, key=lambda x: (x[1], -pop(x[0]), x[0])):
        if not covered(mask, cost):
            kept.append((mask, cost))
    return kept


def primary_counter(n, edges):
    m = len(edges)
    rows = inequalities(n, edges)
    full = (1 << m) - 1

    # Store residual capacities in separate integer lanes. No feasible
    # subtraction borrows across lanes, even at the largest dilation tested.
    width = max(m * cost for _, cost in rows).bit_length()
    lane = (1 << width) - 1
    initial = sum(cost << (i * width) for i, (_, cost) in enumerate(rows))

    @lru_cache(None)
    def plan(live):
        poll()
        supports = {r & live for r, _ in rows if r & live}
        if all(s == live or not (s & (s - 1)) for s in supports):
            return 0, None

        components = []
        for s in supports:
            separate = []
            for part in components:
                if part & s:
                    s |= part
                else:
                    separate.append(part)
            components = separate + [s]
        if len(components) > 1:
            return max(plan(c)[0] for c in components), tuple(components)

        # Minimize the number of nested coordinate loops before reaching
        # independent factors or a bounded simplex.
        def score(bit):
            rest = live ^ bit
            crossing = sum(1 for r, _ in rows if r & rest and r & ~rest)
            return plan(rest)[0], crossing, bit

        depth, _, bit = min(score(bit) for bit in bits(live))
        return depth + 1, bit

    def bound(state, shifts):
        if len(shifts) == 1:
            return (state >> shifts[0]) & lane
        return min((state >> s) & lane for s in shifts)

    def build(live):
        groups = {}
        for i, (r, _) in enumerate(rows):
            if r & live:
                groups.setdefault(r & live, []).append(i * width)
        keep = sum(lane << s for shifts in groups.values() for s in shifts)
        _, action = plan(live)

        if action is None:
            d = pop(live)
            whole = groups.get(live, ())
            singles = [ss for r, ss in groups.items() if r != live]

            def count(state):
                poll()
                if not whole:
                    return math.prod(bound(state, ss) + 1 for ss in singles)
                total = bound(state, whole)
                if d == 1:
                    return total + 1
                # Stars and bars, with inclusion-exclusion for upper bounds.
                terms = [(total, 1)]
                for ss in singles:
                    excluded = bound(state, ss) + 1
                    if excluded <= total:
                        terms += [(a - excluded, -sign) for a, sign in terms
                                  if a >= excluded]
                return sum(sign * math.comb(a + d, d) for a, sign in terms)

        elif isinstance(action, tuple):
            children = [build(c) for c in action]

            def count(state):
                poll()
                return math.prod(f(state & mask) for mask, f in children)

        else:
            nextmask, child = build(live ^ action)
            shifts = [s for r, ss in groups.items() if r & action for s in ss]
            decrement = sum(1 << s for s in shifts) & nextmask

            def count(state):
                poll()
                limit = bound(state, shifts)
                start = state & nextmask
                return sum(child(start - v * decrement) for v in range(limit + 1))

        return keep, lru_cache(maxsize=16384)(count)

    _, root = build(full)
    plan.cache_clear()
    return lambda t: root(initial * t)


def multiply_linear(coeffs, a):
    """Multiply an ascending coefficient vector by X-a."""
    out = [0] * (len(coeffs) + 1)
    for i, c in enumerate(coeffs):
        out[i] -= a * c
        out[i + 1] += c
    return out


def power_numerators(values):
    # Newton forward differences. The common denominator is m!.
    m = len(values) - 1
    denominator = math.factorial(m)
    result = [0] * (m + 1)
    falling = [1]
    diff = list(values)
    for k in range(m + 1):
        scale = diff[0] * (denominator // math.factorial(k))
        for i, c in enumerate(falling):
            result[i] += scale * c
        falling = multiply_linear(falling, k)
        diff = [b - a for a, b in zip(diff, diff[1:])]
    return result


def matching_hull_facets(edges):
    # Independent verifier: generate the defining 0/1 points, then build
    # their convex hull by exact incremental facet updates.
    m = len(edges)
    matchings = [(0, 0)]
    for i, (u, v) in enumerate(edges):
        ends = (1 << u) | (1 << v)
        matchings += [(p | (1 << i), occupied | ends) for p, occupied in matchings
                      if not (occupied & ends)]

    # A row (a_0,...,a_{m-1},b) denotes a.x <= b. Each value is the
    # incidence bitset of the points on the facet, starting with 0,e_0,... .
    base = (1 << (m + 1)) - 1
    facets = {(1,) * m + (1,): base ^ 1}
    for i in range(m):
        row = tuple(-int(j == i) for j in range(m)) + (0,)
        facets[row] = base ^ (1 << (i + 1))

    marker = 1 << (m + 1)
    for p, _ in matchings:
        if pop(p) < 2:
            continue
        poll()
        coords = [i for i in range(m) if p & (1 << i)]
        old = list(facets)
        incidence = [facets[f] for f in old]
        slack = [f[-1] - sum(f[i] for i in coords) for f in old]
        neg = [i for i, s in enumerate(slack) if s < 0]
        pos = [i for i, s in enumerate(slack) if s > 0]
        if not neg:
            raise ArithmeticError("distinct matching vector was not extreme")
        facets = {f: incidence[i] | (marker if slack[i] == 0 else 0)
                  for i, f in enumerate(old) if slack[i] >= 0}

        # New facets cone the new point over horizon ridges. Two distinct
        # facets share a ridge iff no third facet contains their intersection.
        for i in neg:
            for j in pos:
                poll()
                common = incidence[i] & incidence[j]
                if pop(common) < m - 1:
                    continue
                if any(k != i and k != j and (inc & common) == common
                       for k, inc in enumerate(incidence)):
                    continue
                row = [slack[j] * a - slack[i] * b for a, b in zip(old[i], old[j])]
                g = 0
                for a in row:
                    g = math.gcd(g, a)
                facets[tuple(a // g for a in row)] = common | marker
        marker <<= 1
    return list(facets)


def definition_counts(edges):
    m = len(edges)
    facets = matching_hull_facets(edges)
    lower = {tuple(-int(i == j) for i in range(m)) + (0,) for j in range(m)}
    if not lower.issubset(facets):
        raise ArithmeticError("matching hull lost a coordinate facet")
    rows = sorted(set(facets) - lower)
    if any(min(r[:-1]) < 0 or r[-1] <= 0 for r in rows):
        raise ArithmeticError("unexpected facet of a down-closed hull")

    # Separate coordinate-slicing implementation; after fixing a coordinate,
    # merge identical suffix normals by taking their minimum residual bound.
    normals = [r[:-1] for r in rows]
    rhs = [r[-1] for r in rows]
    layers = []
    for _ in range(m):
        active = [(i, a[0]) for i, a in enumerate(normals) if a[0]]
        sources = {}
        for i, a in enumerate(normals):
            if any(a[1:]):
                sources.setdefault(a[1:], []).append((i, a[0]))
        normals = sorted(sources)
        layers.append((active, [sources[a] for a in normals]))

    @lru_cache(maxsize=65536)
    def scan(k, caps):
        poll()
        active, sources = layers[k]
        limit = min(caps[i] // w for i, w in active)
        if k + 1 == m:
            return limit + 1
        result = 0
        for v in range(limit + 1):
            child = tuple(min(caps[i] - v * w for i, w in group) for group in sources)
            result += scan(k + 1, child)
        return result

    try:
        return [scan(0, tuple(t * b for b in rhs)) for t in range(m + 1)]
    finally:
        scan.cache_clear()


def verify(edges, values, power, numerator):
    direct = definition_counts(edges)
    if direct != values:
        raise ArithmeticError("definition-based lattice counts disagree")
    # Independent Lagrange interpolation, extracting only the requested power.
    m = len(edges)
    check = 0
    for i, value in enumerate(direct):
        poly = [1]
        for j in range(m + 1):
            if j != i:
                nxt = [0] + poly
                for k, c in enumerate(poly):
                    nxt[k] -= j * c
                poly = nxt
        sign = -1 if (m - i) % 2 else 1
        check += sign * math.comb(m, i) * value * poly[power]
    if check != numerator or check >= 0:
        raise ArithmeticError("independent coefficient verification failed")
    den = math.factorial(m)
    g = math.gcd(check, den)
    return f"{check // g}/{den // g}"


def coverage(last, number):
    if last is None:
        return "No graph completed."
    return (
        f"{number} connected simple graph isomorphism classes with 3<=n<=7 and "
        f"m<=12, exactly those with (m,b,n,c)<={last} lexicographically; "
        "b=1 for bipartite graphs and 0 otherwise, and c is the minimum of "
        "sum(2^(j*(j-1)/2+i) for edges i<j) over labelings 0,...,n-1 "
        "in nondecreasing vertex degree; all dilations t=0,...,m."
    )


def main():
    global DEADLINE
    last = None
    number = 0
    verifying = False
    witness = None
    status = "none_found"
    try:
        for key in catalogue():
            poll()
            m, _, n, code = key
            edges = graph_edges(n, code)
            counter = primary_counter(n, edges)
            values = [counter(t) for t in range(m + 1)]
            del counter
            nums = power_numerators(values)
            bad = next((i for i, c in enumerate(nums) if c < 0), None)
            if bad is not None:
                verifying = True
                DEADLINE = START + 885
                coefficient = verify(edges, values, bad, nums[bad])
                witness = {"vertex_count": n, "edges": edges, "ehrhart_degree": m,
                           "power": bad, "coefficient": coefficient}
                status = "counterexample"
            last = key
            number += 1
            if witness is not None:
                note = "The negative coefficient was independently verified from the convex hull of all matching vectors."
                break
        else:
            note = "The entire specified graph range had nonnegative coefficients."
    except TimeUp:
        if verifying:
            status = "error"
            note = "Independent verification did not finish within the time budget."
        else:
            note = "The time cutoff was reached without a negative coefficient in the completed range."
    except Exception as exc:
        status = "error"
        witness = None
        note = f"The computation stopped with {type(exc).__name__}: {exc}."
    return {"status": status, "checked": coverage(last, number),
            "witness": witness, "note": note}


if __name__ == "__main__":
    print(json.dumps(main(), separators=(",", ":")))
```
