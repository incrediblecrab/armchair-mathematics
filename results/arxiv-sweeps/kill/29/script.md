```python
import sys
import time

START = time.monotonic()
sys.dont_write_bytecode = True

import json
from functools import lru_cache
from itertools import combinations, permutations

MAX_N = 9
MAX_EXTRA = 4
SEARCH_END = START + 850
VERIFY_END = START + 875


class TimeLimit(Exception):
    pass


def check_time(deadline=SEARCH_END):
    if time.monotonic() >= deadline:
        raise TimeLimit


def matrix(n, edges):
    rows = [bytearray(n) for _ in range(n)]
    for u, v, w in edges:
        rows[u][v] = rows[v][u] = w
    return tuple(map(bytes, rows))


def refine(edges, colors, bits):
    # Each digit is a count into one color class. The digit base exceeds
    # every possible weighted degree, so addition cannot carry.
    while True:
        units = [1 << (bits * c) for c in colors]
        totals = [0] * len(colors)
        for u, v, w in edges:
            totals[u] += w * units[v]
            totals[v] += w * units[u]

        keys = list(zip(colors, totals))
        names = {key: i for i, key in enumerate(sorted(set(keys)))}
        new = tuple(names[key] for key in keys)
        if new == colors:
            sizes = [0] * len(names)
            rows = [0] * len(names)
            for c, total in keys:
                sizes[c] += 1
                rows[c] = total
            return colors, tuple(zip(sizes, rows))
        colors = new


def forced_blocks(quotient, bits):
    # A singleton endpoint fixes its entire block. A symmetric loopless
    # regular block of order 2 or 3 is fixed by its row sum as well.
    # If every other potentially ambiguous block is zero, ANY bijection
    # respecting the classes preserves the whole matrix.
    earlier_nonsingletons = 0
    digit = (1 << bits) - 1
    for i, (size, row) in enumerate(quotient):
        if size > 1:
            here = digit << (bits * i)
            if row & earlier_nonsingletons or (size > 3 and row & here):
                return False
            earlier_nonsingletons |= here
    return True


def isomorphic(a, ca, b, cb):
    choices = [tuple(v for v, d in enumerate(cb) if d == c) for c in ca]
    order = sorted(range(len(a)), key=lambda u: len(choices[u]))
    image = []

    def extend(i, used):
        if i == len(order):
            return True
        u = order[i]
        for v in choices[u]:
            if used & (1 << v):
                continue
            if all(a[u][order[j]] == b[v][x] for j, x in enumerate(image)):
                image.append(v)
                if extend(i + 1, used | (1 << v)):
                    return True
                image.pop()
        return False

    return extend(0, 0)


def supports(n, bits):
    # Every connected outerplanar support extends, in some circular vertex
    # order, to a polygon triangulation (a single edge for n=2). Deleting
    # edges from one representative per isomorphism class is sufficient.
    pairs = tuple(combinations(range(n), 2))
    bit = {pair: 1 << i for i, pair in enumerate(pairs)}

    @lru_cache(None)
    def triang(i, j):
        side = bit[i, j]
        if j == i + 1:
            return (side,)
        return tuple(side | a | b
                     for k in range(i + 1, j)
                     for a in triang(i, k) for b in triang(k, j))

    level = set(triang(0, n - 1))
    triang.cache_clear()
    result = []
    for m in range(2 * n - 3, n - 2, -1):
        following = set()
        buckets = {}
        for mask in sorted(level):
            check_time()
            edges = tuple((u, v, 1) for i, (u, v) in enumerate(pairs)
                          if mask & (1 << i))
            a = matrix(n, edges)
            seen = {0}
            stack = [0]
            while stack:
                for v, w in enumerate(a[stack.pop()]):
                    if w and v not in seen:
                        seen.add(v)
                        stack.append(v)
            if len(seen) != n:
                continue

            colors, q = refine(edges, (0,) * n, bits)
            bucket = buckets.setdefault(q, [])
            if any(isomorphic(a, colors, b, d) for b, d in bucket):
                continue
            bucket.append((a, colors))
            result.append(edges)

            if m > n - 1:
                remaining = mask
                while remaining:
                    edge = remaining & -remaining
                    following.add(mask ^ edge)
                    remaining ^= edge
        level = following
    return result


def assignments(base, extra):
    double = [(u, v, 2) for u, v, _ in base]
    triple = [(u, v, 3) for u, v, _ in base]
    for threes in range(extra // 2 + 1):
        for changed in combinations(range(len(base)), extra - threes):
            edges = list(base)
            for i in changed:
                edges[i] = double[i]
            for heavy in combinations(changed, threes):
                for i in heavy:
                    edges[i] = triple[i]
                yield edges
                for i in heavy:
                    edges[i] = double[i]


def verify(pair):
    # Independent verifier, operating on exactly the objects to be printed.
    a, b = (g["matrix"] for g in pair)
    ra, rb = (g["root"] for g in pair)
    n = len(a)
    if n != len(b) or not (0 <= ra < n and 0 <= rb < n):
        raise ValueError("invalid witness orders or roots")

    for g in (a, b):
        if any(len(row) != n for row in g):
            raise ValueError("nonsquare witness matrix")
        for i in range(n):
            for j in range(n):
                w = g[i][j]
                if (type(w) is not int or not 0 <= w <= 3
                        or w != g[j][i] or (i == j and w)):
                    raise ValueError("invalid multiplicity matrix")

        edges = [(i, j) for i in range(n) for j in range(i + 1, n) if g[i][j]]
        if sum(g[i][j] - 1 for i, j in edges) > MAX_EXTRA:
            raise ValueError("witness outside the extra-copy bound")
        reached = {0}
        for _ in range(n - 1):
            reached |= {v for u in reached for v in range(n) if g[u][v]}
        if len(reached) != n:
            raise ValueError("disconnected witness")

        # Labels were retained in polygon order: straight chords give an
        # explicit outer-face drawing iff disjoint endpoints do not alternate.
        for (i, j), (k, l) in combinations(edges, 2):
            if i < k < j < l or k < i < l < j:
                raise ValueError("invalid outer-face drawing certificate")

    colors = [int(v == r) for r in (ra, rb) for v in range(n)]
    while True:
        check_time(VERIFY_END)
        names = {}
        new = []
        for offset, g in ((0, a), (n, b)):
            for v, row in enumerate(g):
                bag = tuple(sorted(colors[offset + u]
                                   for u, w in enumerate(row) for _ in range(w)))
                key = (colors[offset + v], bag)
                new.append(names.setdefault(key, len(names)))
        if sorted(new[:n]) != sorted(new[n:]):
            raise ValueError("joint refinement distinguishes the witness")
        if len(names) == len(set(colors)):
            break
        colors = new

    for rest in permutations(v for v in range(n) if v != rb):
        check_time(VERIFY_END)
        p = list(rest)
        p.insert(ra, rb)
        if all(a[i][j] == b[p[i]][p[j]] for i in range(n) for j in range(i)):
            raise ValueError("a root-preserving isomorphism exists")


class Coverage:
    full = 1
    n = 2
    total = None
    cases = 0
    roots = 0

    def describe(self):
        parts = ["Loopless connected outerplanar supports up to isomorphism, "
                 "multiplicities 1..3 on support edges, at most four extra copies"]
        if self.full >= 2:
            parts.append(f"all assignments and roots for n=2..{self.full}")
        if self.total is not None:
            parts.append(f"n={self.n}: all total edge weights below {self.total}; "
                         f"at weight {self.total}, all roots of the first {self.cases} "
                         "assignments in the script's deterministic generator order")
            if self.roots:
                parts.append(f"also roots 0..{self.roots - 1} of the next assignment")
        elif self.full < 2:
            parts.append("no completed assignments")
        return "; ".join(parts)


def probe(edges, bits, starts, table, progress):
    n = len(starts)
    _, unrooted = refine(edges, (0,) * n, bits)
    # Rooted equivalence implies unrooted equivalence with corresponding
    # unrooted colors at the roots. Forced blocks therefore settle all roots.
    if forced_blocks(unrooted, bits):
        return None

    a = None
    for r, initial in enumerate(starts):
        colors, q = refine(edges, initial, bits)
        if not forced_blocks(q, bits):
            # Sorted refinement names are invariant under relabeling. Equal
            # quotients give a common equitable partition on the disjoint
            # union, with equal class sizes and the root class distinguished.
            key = (colors[r], q)
            if a is None:
                a = matrix(n, edges)
            previous = table.get(key)
            if previous is None:
                table[key] = (a, r, colors)
            else:
                b, s, other_colors = previous
                if not isomorphic(a, colors, b, other_colors):
                    pair = [{"root": t, "matrix": list(map(list, g))}
                            for g, t in ((b, s), (a, r))]
                    verify(pair)
                    progress.roots = r + 1
                    return pair
        progress.roots = r + 1
    return None


def search(progress):
    for n in range(2, MAX_N + 1):
        progress.n, progress.total = n, None
        bits = (3 * (n - 1)).bit_length()
        bases = supports(n, bits)
        starts = [tuple(int(v == r) for v in range(n)) for r in range(n)]

        # Total weight is invariant after the first refinement. Keeping all
        # supports in the same weight bucket also tests simple vs. nonsimple.
        for total in range(n - 1, 2 * n - 3 + MAX_EXTRA + 1):
            progress.total, progress.cases, progress.roots = total, 0, 0
            table = {}
            for base in bases:
                check_time()
                extra = total - len(base)
                if not 0 <= extra <= min(MAX_EXTRA, 2 * len(base)):
                    continue
                for edges in assignments(base, extra):
                    check_time()
                    witness = probe(edges, bits, starts, table, progress)
                    if witness is not None:
                        return witness
                    progress.cases += 1
                    progress.roots = 0
        progress.full, progress.total = n, None
    return None


def main():
    progress = Coverage()
    witness = None
    try:
        witness = search(progress)
        if witness is None:
            status = "none_found"
            note = "The bounded search was exhausted without a counterexample."
        else:
            status = "counterexample"
            note = "Independent joint refinement and exhaustive root-preserving permutation checks verified the witness."
    except TimeLimit:
        status = "none_found"
        note = "The time cutoff was reached without an independently verified counterexample."
    except Exception as exc:
        status = "error"
        note = f"The search stopped with {type(exc).__name__}: {exc}."

    print(json.dumps({"status": status, "checked": progress.describe(),
                      "witness": witness, "note": note}, separators=(",", ":")))


if __name__ == "__main__":
    main()
```
