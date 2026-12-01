```python
import time

START = time.monotonic()
SEARCH_END = START + 775
HARD_END = START + 885  # Reserve time for independent verification and JSON output.

import json
from functools import lru_cache
from itertools import permutations
from random import Random


class OutOfTime(Exception):
    pass


class Candidate(Exception):
    pass


limit = SEARCH_END
coverage = []
coefficient_checks = 0


def clock():
    if time.monotonic() >= limit:
        raise OutOfTime


def swap(p, i, j):
    return p[:i] + (p[j],) + p[i + 1:j] + (p[i],) + p[j + 1:]


@lru_cache(maxsize=65536)
def length(p):
    return sum(a > b for i, a in enumerate(p) for b in p[i + 1:])


@lru_cache(maxsize=32768)
def inverse(p):
    q = [0] * len(p)
    for i, v in enumerate(p):
        q[v] = i
    return tuple(q)


@lru_cache(maxsize=65536)
def desc(p):
    return sum(1 << i for i in range(len(p) - 1) if p[i] > p[i + 1])


def extremal(a, b):
    return not (desc(b) & ~desc(a) or desc(inverse(b)) & ~desc(inverse(a)))


@lru_cache(maxsize=None)
def layout(n):
    # Each rank count occupies one unsigned lane, with a separate guard bit.
    bits = n.bit_length() + 1
    units = [1 << (j * bits) for j in range(n)]
    return sum(units) << (bits - 1), tuple(sum(units[v:]) for v in range(n))


@lru_cache(maxsize=32768)
def rows(p):
    weights = layout(len(p))[1]
    result = []
    r = 0
    for v in p:
        r += weights[v]
        result.append(r)
    return tuple(result)


def le(a, b):
    g = layout(len(a))[0]
    return all(((g + u - v) & g) == g for u, v in zip(rows(a), rows(b)))


def interval(a, b):
    n = len(a)
    g, weights = layout(n)
    upper_counts, lower_counts = rows(a), rows(b)
    prefix = [0] * n

    def visit(i, unused, r):
        clock()
        if not unused:
            yield tuple(prefix)
            return
        choices = unused
        while choices:
            bit = choices & -choices
            choices ^= bit
            v = bit.bit_length() - 1
            t = r + weights[v]
            if (((g + upper_counts[i] - t) & g) == g and
                    ((g + t - lower_counts[i]) & g) == g):
                prefix[i] = v
                yield from visit(i + 1, unused ^ bit, t)

    yield from visit(0, (1 << n) - 1, 0)


def cycles(p):
    labels = [-1] * len(p)
    count = 0
    for i in range(len(p)):
        if labels[i] < 0:
            while labels[i] < 0:
                labels[i] = count
                i = p[i]
            count += 1
    return count, labels


def upmoves(p):
    for i, v in enumerate(p):
        ceiling = len(p)
        for j in range(i + 1, len(p)):
            if v < p[j] < ceiling:
                ceiling = p[j]
                yield i, j


def chain_graph(a, b):
    p = a
    moves = []
    components = [{i} for i in range(len(a))]
    while p != b:
        clock()
        for i, j in upmoves(p):
            z = swap(p, i, j)
            if le(z, b):
                moves.append((i, j))
                u = next(s for s in components if i in s)
                v = next(s for s in components if j in s)
                if u is not v:
                    components.remove(v)
                    u.update(v)
                p = z
                break
        else:
            raise ArithmeticError("no saturated chain for comparable endpoints")
    return moves if len(components) == 1 else None


def accumulate(out, p, shift, sign):
    if p:
        out.extend([0] * max(0, len(p) + shift - len(out)))
        for i, v in enumerate(p, shift):
            out[i] += sign * v


def mu(a, b, d):
    if d <= 0 or not d & 1:
        return 0
    if d == 1:
        return 1  # Callers have already established comparability.
    if not extremal(a, b):
        return 0
    p = kl(a, b)
    k = (d - 1) // 2
    return p[k] if k < len(p) else 0


@lru_cache(maxsize=65536)
def kl(a, b):
    # Ordinary KL simple-descent recursion. If bs<b and as>a, then
    # P[a,b]=P[as,b]; for odd gap >1 this also proves the extremal shortcut.
    clock()
    if not le(a, b):
        return ()
    d = length(b) - length(a)
    if d <= 2:
        return (1,)
    mask = desc(b)
    missing = mask & ~desc(a)
    if missing:
        i = (missing & -missing).bit_length() - 1
        return kl(swap(a, i, i + 1), b)
    ai, bi = inverse(a), inverse(b)
    missing = desc(bi) & ~desc(ai)
    if missing:
        i = (missing & -missing).bit_length() - 1
        return kl(swap(ai, i, i + 1), bi)

    choices = mask
    while choices:
        bit = choices & -choices
        choices ^= bit
        i = bit.bit_length() - 1
        v = swap(b, i, i + 1)
        if not le(a, v):
            return kl(swap(a, i, i + 1), v)

    i = (mask & -mask).bit_length() - 1
    v = swap(b, i, i + 1)
    out = list(kl(swap(a, i, i + 1), v))
    accumulate(out, kl(a, v), 1, 1)
    lv = length(v)
    for z in interval(a, v):
        if z[i] > z[i + 1]:
            gap = lv - length(z)
            u = mu(z, v, gap)
            if u:
                accumulate(out, kl(a, z), (gap + 1) // 2, -u)
    while out and out[-1] == 0:
        out.pop()
    return tuple(out)


def examine(a, b):
    global coefficient_checks
    n = len(a)
    d = length(b) - length(a)
    if d < n - 1 or d <= 0 or not d & 1 or d > 2 * n - 3:
        return None
    if d > 1 and not extremal(a, b):
        return None
    ai = inverse(a)
    c = cycles(tuple(ai[v] for v in b))[0]
    if d != n + c - 2 or not le(a, b):
        return None
    for i, v in enumerate(a):
        if (v == b[i] and
                sum(t >= v for t in a[:i]) == sum(t >= v for t in b[:i])):
            return None
    moves = chain_graph(a, b)
    if moves is None:
        return None
    u = mu(a, b, d)
    coefficient_checks += 1
    if u > 1:
        return a, b, moves, u
    return None


def sweep(n):
    # Index lower endpoints by length and required left/right descents.
    ps = list(permutations(range(n)))
    by_len = [0] * (n * (n - 1) // 2 + 1)
    right, left = [0] * (n - 1), [0] * (n - 1)
    for j, p in enumerate(ps):
        clock()
        bit = 1 << j
        by_len[length(p)] |= bit
        r, l = desc(p), desc(inverse(p))
        for i in range(n - 1):
            if (r >> i) & 1:
                right[i] |= bit
            if (l >> i) & 1:
                left[i] |= bit

    def intersections(table):
        masks = [(1 << len(ps)) - 1]
        for column in table:
            masks += [v & column for v in masks]
        return masks

    right, left = intersections(right), intersections(left)
    for d in range(1, 2 * n - 2, 2):
        if d < n - 1:
            continue
        for b in ps:
            clock()
            k = length(b) - d
            if k < 0:
                continue
            pool = by_len[k]
            if d > 1:
                pool &= right[desc(b)] & left[desc(inverse(b))]
            while pool:
                bit = pool & -pool
                pool ^= bit
                yield ps[bit.bit_length() - 1], b


KNOWN = (tuple(map(int, "4321098765")), tuple(map(int, "9467182350")))


def insertions():
    def put(p, pos, value):
        q = tuple(v + (v >= value) for v in p)
        return q[:pos] + (value,) + q[pos:]

    pairs = set()
    for v in range(11):
        for i in range(11):
            for j in range(11):
                pairs.add((put(KNOWN[0], i, v), put(KNOWN[1], j, v)))
    yield from sorted(pairs, key=lambda ab: (length(ab[1]) - length(ab[0]), ab))


def rectangles(n):
    # Guaranteed comparable full-cycle pairs of gap n-1, not fixed-point lifts.
    for k in range(1, n // 2 + 1):
        h = n - k
        b = tuple(range(h, n)) + tuple(range(h))
        a = (0,) + tuple(range(h, n - 1)) + tuple(range(1, h)) + (n - 1,)
        yield a, b


def walks(n, d):
    # First join relative cycles to form a tree; subsequent swaps split cycles.
    # Every completed walk thus has a connected chain and d=n+c-2.
    for trial in range(512):
        rng = Random(((n * 64 + d) << 20) + trial)
        if trial % 3 == 0:
            blocks = [0, n // 2, n]
        elif trial % 3 == 1:
            blocks = [0] + sorted(rng.sample(range(1, n), rng.randrange(1, 5))) + [n]
        else:
            blocks = None
        if blocks:
            a = tuple(v for lo, hi in zip(blocks, blocks[1:])
                      for v in range(hi - 1, lo - 1, -1))
        else:
            q = list(range(n))
            rng.shuffle(q)
            a = tuple(q)
        p = a
        ai = inverse(a)
        for step in range(d):
            clock()
            labels = cycles(tuple(ai[v] for v in p))[1]
            opts = [(i, j) for i, j in upmoves(p)
                    if (labels[i] != labels[j]) == (step < n - 1)]
            if not opts:
                yield None
                break
            if step == d - 1:
                preferred = [(i, j) for i, j in opts if extremal(a, swap(p, i, j))]
                opts = preferred or opts
            i, j = rng.choice(opts)
            p = swap(p, i, j)
        else:
            yield a, p


def phase(name, seconds, stream):
    global limit
    if time.monotonic() >= SEARCH_END:
        return
    limit = min(SEARCH_END, time.monotonic() + seconds)
    record = [name, 0, False]
    coverage.append(record)
    try:
        for obj in stream:
            clock()
            hit = examine(*obj) if obj is not None else None
            record[1] += 1
            if hit is not None:
                raise Candidate(hit)
        record[2] = True
    except OutOfTime:
        pass  # The unfinished item is not counted in the prefix.


def verify(x, w, moves, reported):
    # Independent verifier: literal rank tests, chain replay, and the defining
    # R recursion and triangular bar identity, without calling the search KL code.
    n = len(x)

    def require(ok, message):
        if not ok:
            raise ArithmeticError(message)

    def invs(p):
        return sum(p[i] > p[j] for j in range(n) for i in range(j))

    @lru_cache(maxsize=32768)
    def ranks(p):
        return tuple(tuple(sum(v <= j for v in p[:r]) for j in range(n))
                     for r in range(1, n))

    def below(a, b):
        return all(u >= v for ra, rb in zip(ranks(a), ranks(b))
                   for u, v in zip(ra, rb))

    def exchange(p, i, j):
        q = list(p)
        q[i], q[j] = q[j], q[i]
        return tuple(q)

    require(len(w) == n and sorted(x) == sorted(w) == list(range(n)), "not permutations")
    d = invs(w) - invs(x)
    require(d > 0 and d % 2 == 1 and below(x, w), "bad endpoints")
    unseen = set(range(n))
    c = 0
    while unseen:
        j = min(unseen)
        while j in unseen:
            unseen.remove(j)
            j = x.index(w[j])
        c += 1
    require(d == n + c - 2, "wrong genus")
    for i in range(n):
        if x[i] == w[i]:
            require(sum(x[k] >= x[i] for k in range(i)) !=
                    sum(w[k] >= w[i] for k in range(i)), "cancellable entry")

    neighbors = [set() for _ in x]
    p = x
    for i, j in moves:
        require(0 <= i < j < n, "bad transposition")
        q = exchange(p, i, j)
        require(invs(q) == invs(p) + 1 and below(p, q), "not a Bruhat cover")
        neighbors[i].add(j)
        neighbors[j].add(i)
        p = q
    require(p == w and len(moves) == d, "wrong chain")
    reached, stack = {0}, [0]
    while stack:
        new = neighbors[stack.pop()] - reached
        reached.update(new)
        stack.extend(new)
    require(len(reached) == n, "disconnected chain")

    @lru_cache(maxsize=65536)
    def R(a, b):
        clock()
        if a == b:
            return (1,)
        if not below(a, b):
            return ()
        j = max(i for i in range(n - 1) if b[i] > b[i + 1])
        u, v = exchange(a, j, j + 1), exchange(b, j, j + 1)
        if a[j] > a[j + 1]:
            return R(u, v)
        f, g = R(u, v), R(a, v)
        result = [0] * (1 + max(len(f), len(g)))
        for k, t in enumerate(f):
            result[k + 1] += t
        for k, t in enumerate(g):
            result[k] -= t
            result[k + 1] += t
        return tuple(result)

    # Descend by all covers, computing a whole length layer before using it.
    P = {w: (1,)}
    layer = {w}
    for gap in range(1, d + 1):
        lower = set()
        for b in layer:
            clock()
            for j in range(1, n):
                for i in range(j):
                    if b[i] > b[j] and not any(b[j] < t < b[i] for t in b[i + 1:j]):
                        a = exchange(b, i, j)
                        if a not in lower and below(x, a):
                            lower.add(a)
        pending = {}
        for a in lower:
            rhs = [0] * (gap + 1)
            for z, f in P.items():
                clock()
                if below(a, z):
                    for i, t in enumerate(R(a, z)):
                        for j, u in enumerate(f):
                            rhs[i + j] += t * u
            # R[a,a]P[a,w] cannot affect the high half.
            f = tuple(rhs[gap - k] for k in range((gap + 1) // 2))
            for k, t in enumerate(f):
                rhs[k] += t
                rhs[gap - k] -= t
            require(not any(rhs), "defining polynomial identity failed")
            pending[a] = f
        P.update(pending)
        layer = lower
    k = (d - 1) // 2
    require(x in P and P[x][k] == reported and reported >= 2, "coefficient mismatch")
    return {
        "m": n, "x": [v + 1 for v in x], "w": [v + 1 for v in w],
        "d": d, "c": c, "G": 0, "degree": k, "coefficient": P[x][k],
        "chain_swaps": [[i + 1, j + 1] for i, j in moves],
        "graph_edges": [[i + 1, j + 1] for i, j in sorted(set(moves))],
    }


def search():
    # Bound each exhaustive sweep so an unfinished factorial range cannot
    # prevent genuine higher-rank tests. Within sweeps use increasing gap.
    for n, seconds in enumerate((2, 2, 4, 8, 18, 35, 75), 2):
        phase(f"sweep({n})", seconds, sweep(n))
    phase("known10", 2, [KNOWN])
    phase("insert11", 18, insertions())

    # Order targeted strata by gap, then rank; try the cheap structured
    # full-cycle family before walks of the same size.
    strata = sorted((d, n) for n in range(9, 15)
                    for d in range(n - 1, min(2 * n - 2, n + 6)) if d % 2)
    for d, n in strata:
        if time.monotonic() >= SEARCH_END:
            break
        if d == n - 1:
            phase(f"rectangles({n})", 14, rectangles(n))
        phase(f"walks({n},{d})", 24, walks(n, d))


def main():
    global limit
    witness = None
    try:
        try:
            search()
        except Candidate as found:
            limit = HARD_END
            witness = verify(*found.args[0])
        status = "counterexample" if witness is not None else "none_found"
        if witness is not None:
            note = "The chain and the coefficient were independently verified from the definitions."
        else:
            note = (f"No refutation was found, with {coefficient_checks} connected eligible "
                    "pairs evaluated after descent pruning (counting repeated endpoints).")
    except OutOfTime:
        status = "error"
        note = "Independent verification exceeded its time budget, so no witness is reported."
    except Exception as exc:
        status = "error"
        note = f"The computation stopped with {type(exc).__name__}: {exc}."

    checked = (
        "Completed prefix lengths of the script's deterministic generators "
        "(* means exhausted): "
        + ", ".join(f"{name}={count}{'*' if done else ''}" for name, count, done in coverage)
        + "; sweep(m) orders (d,w,x) lexicographically after the necessary odd-gap, "
          "gap-bound and descent tests; known10 is the literal seed; insert11 sorts "
          "distinct single insertions by (d,x,w); rectangles uses increasing k; "
          "walks(m,d) uses zero-based trial indices and counts dead ends as empty trials."
    )
    print(json.dumps({"status": status, "checked": checked, "witness": witness, "note": note},
                     separators=(",", ":")))


if __name__ == "__main__":
    main()
```
