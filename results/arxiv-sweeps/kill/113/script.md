```python
from time import monotonic

START = monotonic()
SEARCH_END = START + 875
VERIFY_END = START + 892

import json
from collections import Counter
from fractions import Fraction
from itertools import islice, permutations
from math import comb, factorial


class OutOfTime(Exception):
    pass


def tick(end=SEARCH_END):
    if monotonic() >= end:
        raise OutOfTime


popcount = getattr(int, "bit_count", lambda x: bin(x).count("1"))


def blocks():
    # The reported claim has no numerical checked range. Start with the
    # suggested window, then enlarge both bounds, cheapest estimated blocks
    # first within each window. Estimates are never used to reject a case.
    def cost(pair):
        h, n = pair
        work = n**3
        for a in range(1, h // 2 + 1):
            b = h - a
            multisets = comb((1 << a) + b - 2, b)
            work += multisets * b * (factorial(a) + n**a)
        return work * (1 << (n * (n - 1) // 2)) // factorial(n)

    for extra in range(5):
        tick()
        H, N = 7 + extra, 6 + extra
        sizes = [(h, n) for h in range(2, H + 1) for n in range(1, N + 1)
                 if extra == 0 or h == H or n == N]
        yield from sorted(sizes, key=cost)


def hosts(n):
    # code[j] records the neighbors of j among vertices 0,...,j-1.
    # Take the lexicographically greatest code over labelings. Its every
    # prefix is canonical: improving the prefix would improve the whole code.
    rows = [0] * n
    code = [0] * n

    def canonical(k):
        twins = [1 << i for i in range(k)]
        for i in range(k):
            for j in range(i):
                if not ((rows[i] ^ rows[j]) & ~((1 << i) | (1 << j))):
                    twins[i] |= 1 << j
                    twins[j] |= 1 << i

        order = []

        def better(rest):
            want = code[len(order)]
            options = rest
            while options:
                tick()
                bit = options & -options
                v = bit.bit_length() - 1
                # Swapping two remaining twins fixes the entire chosen prefix.
                options &= ~twins[v]
                value = sum(1 << j for j, b in enumerate(order) if rows[v] & b)
                if value > want:
                    return True
                if value == want and rest != bit:
                    order.append(bit)
                    if better(rest ^ bit):
                        return True
                    order.pop()
            return False

        return not better((1 << k) - 1)

    def extend(k):
        tick()
        if k == n:
            yield tuple(rows)
            return
        bit = 1 << k
        for mask in range(bit):
            tick()
            # Try placing the new vertex earlier while fixing the prefix.
            if any((mask & ((1 << j) - 1)) > code[j] for j in range(k)):
                continue
            rows[k] = code[k] = mask
            for j in range(k):
                if mask & (1 << j):
                    rows[j] |= bit
            if canonical(k + 1):
                yield from extend(k + 1)
            for j in range(k):
                rows[j] &= ~bit
            rows[k] = 0

    yield from extend(0)


def sources(h):
    # For connected H the two color classes are unique up to exchange.
    # Sort the larger side's neighborhood masks; minimize over permutations
    # of the smaller side and, for equal sizes, over transposition as well.
    for a in range(1, h // 2 + 1):
        tick()
        b = h - a
        limit = 1 << a
        cols = []

        def generate(low):
            tick()
            if len(cols) < b:
                for mask in range(low, limit):
                    tick()
                    cols.append(mask)
                    yield from generate(mask)
                    cols.pop()
                return

            reached = 1
            while True:
                tick()
                old = reached
                for c in cols:
                    if c & reached:
                        reached |= c
                if old == reached:
                    break
            if reached != limit - 1:
                return

            key = tuple(cols)
            sides = [key]
            if a == b:
                sides.append(tuple(sum(1 << j for j, c in enumerate(cols)
                                       if c & (1 << i)) for i in range(a)))
            for p in permutations(range(a)):
                tick()
                for side in sides:
                    renamed = tuple(sorted(sum(1 << p[i] for i in range(a)
                                               if c & (1 << i)) for c in side))
                    if renamed < key:
                        return
            yield a, key

        yield from generate(1)


def factors(a, cols):
    # Evaluate a column as soon as its last incident left vertex is assigned.
    levels = [[] for _ in range(a)]
    for mask, multiplicity in Counter(cols).items():
        last = mask.bit_length() - 1
        earlier = tuple(i for i in range(last) if mask & (1 << i))
        levels[last].append((earlier, multiplicity))
    return levels


def hom_count(levels, choices):
    selected = [0] * len(levels)

    def count(i):
        total = 0
        for row, copies in choices:
            tick()
            ways = copies
            for earlier, multiplicity in levels[i]:
                common = row
                for j in earlier:
                    common &= selected[j]
                # Independent choices, with replacement, even for equal columns.
                ways *= popcount(common) ** multiplicity
                if not ways:
                    break
            if ways:
                if i + 1 == len(levels):
                    total += ways
                else:
                    selected[i] = row
                    total += ways * count(i + 1)
        return total

    return count(0)


def verify(w):
    # Rebuild solely from the printable witness, not the search bitmasks.
    def adjacency(size, edges):
        if type(size) is not int or size < 0:
            raise ValueError("invalid graph order")
        adj = [set() for _ in range(size)]
        for u, v in edges:
            tick(VERIFY_END)
            if (type(u) is not int or type(v) is not int or
                    not (0 <= u < size and 0 <= v < size) or
                    u == v or v in adj[u]):
                raise ValueError("invalid simple edge list")
            adj[u].add(v)
            adj[v].add(u)
        return adj

    h, n = w["h"], w["N"]
    H = adjacency(h, w["H_edges"])
    G = adjacency(n, w["G_edges"])
    if n < 1:
        raise ValueError("empty host vertex set")

    color = {}
    order = []
    for root in sorted(range(h), key=lambda v: -len(H[v])):
        if root in color:
            continue
        color[root] = 0
        stack = [root]
        while stack:
            tick(VERIFY_END)
            u = stack.pop()
            order.append(u)
            for v in H[u]:
                if v not in color:
                    color[v] = 1 - color[u]
                    stack.append(v)
                elif color[v] == color[u]:
                    raise ValueError("nonbipartite witness source")

    prior = [H[v].intersection(order[:i]) for i, v in enumerate(order)]
    image = [-1] * h

    def maps(i):
        tick(VERIFY_END)
        if i == h:
            return 1
        total = 0
        for x in range(n):
            tick(VERIFY_END)
            if all(x in G[image[u]] for u in prior[i]):
                image[order[i]] = x
                total += maps(i + 1)
        return total

    actual = maps(0)
    if actual != w["hom"]:
        raise ArithmeticError("independent map count disagrees")
    e, m = len(w["H_edges"]), len(w["G_edges"])
    if not Fraction(actual, n**h) < Fraction(2 * m, n * n) ** e:
        raise ArithmeticError("independent density comparison is not strict")


def run():
    # Strict domain: G may be disconnected, nonbipartite, or have isolates;
    # neither graph has loops or multiple edges. An edgeless H (including
    # the null graph) gives equality with RHS 1. Both sides multiply over
    # components of H, so a strict violation implies a violating connected
    # component with at least one edge.
    done = []
    active = None
    full_hosts = width = full_sources = partial = pairs = 0
    verifying = False

    def result(status, note, witness=None):
        checked = (f"{pairs} pairs up to separate isomorphism, connected bipartite H "
                   f"and simple undirected G; completed (h,N) blocks: {done}")
        if active is not None:
            checked += (f"; in {active}, in this script's generator orders, "
                        f"all H for the first {full_hosts} hosts")
            if width:
                checked += (f", then the first {full_sources} H for each of the "
                            f"next {width} hosts and the next H for the first "
                            f"{partial} of those {width} hosts")
        return {"status": status, "checked": checked, "witness": witness, "note": note}

    try:
        for h, n in blocks():
            active = (h, n)
            full_hosts = width = full_sources = partial = 0
            stream = hosts(n)
            while True:
                tick()
                batch = []
                for rows in islice(stream, 32):
                    tick()
                    # Isolated host images cannot occur for a nonisolated
                    # source vertex. They still count toward n in both densities.
                    choices = tuple(Counter(r for r in rows if r).items())
                    batch.append((rows, choices, sum(map(popcount, rows))))
                if not batch:
                    break
                width = len(batch)
                for a, cols in sources(h):
                    tick()
                    levels = factors(a, cols)
                    e = sum(map(popcount, cols))
                    scale = n ** (2 * e)
                    denom = n**h
                    for rows, choices, twice_m in batch:
                        tick()
                        count = hom_count(levels, choices)
                        if scale * count < denom * twice_m**e:
                            verifying = True
                            w = {
                                "h": h, "N": n, "hom": count,
                                "H_edges": [[i, a + j] for j, c in enumerate(cols)
                                            for i in range(a) if c & (1 << i)],
                                "G_edges": [[i, j] for i in range(n)
                                            for j in range(i + 1, n)
                                            if rows[i] & (1 << j)],
                            }
                            verify(w)
                            pairs += 1
                            partial += 1
                            return result("counterexample",
                                          "Direct map enumeration verified the strict inequality.", w)
                        pairs += 1
                        partial += 1
                    full_sources += 1
                    partial = 0
                full_hosts += width
                width = full_sources = partial = 0
            done.append(active)
            active = None
        return result("none_found", "No strict violation occurred in the completed search.")
    except OutOfTime:
        if verifying:
            return result("error", "Independent verification did not finish before its deadline.")
        return result("none_found", "The search reached its time cutoff without a strict violation.")
    except Exception as exc:
        return result("error", f"Search failed with {type(exc).__name__}: {exc}.")


if __name__ == "__main__":
    print(json.dumps(run(), separators=(",", ":")))
```
