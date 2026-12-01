```python
import time

# Leave time for unwinding, constructing the report, and flushing stdout.
DEADLINE = time.monotonic() + 875

import json
from collections import deque
from itertools import permutations

pop = getattr(int, "bit_count", lambda x: bin(x).count("1"))


class Deadline(Exception):
    pass


def tick():
    if time.monotonic() >= DEADLINE:
        raise Deadline


def bits(x):
    while x:  # At most 10 iterations.
        b = x & -x
        yield b
        x ^= b


# Strict reading: "small" has no numerical definition. Test each of g=1,2,3,4
# separately, using exact overlap counts r=0,...,g, not just r=g.
#
# Minimal nonfaces determine the entire family. Label the r repeated vertices
# first. Every other vertex is either a cone vertex (in no minimal nonface)
# or private to exactly one minimal nonface. Thus each minimal nonface is a
# core mask plus a disjoint private block, possibly empty. Block sizes suffice
# up to relabeling. No empty or singleton minimal nonface is admissible.
def canonical(bare, r):
    # Only the core-only edges are canonicalized; duplicates elsewhere are OK.
    for p in permutations(range(r)):  # Stream, never store the permutations.
        tick()
        image = tuple(sorted(sum(1 << p[i] for i in range(r) if e & (1 << i))
                             for e in bare))
        if image < bare:
            return False
    return True


def schemas(n, r):
    def visit(bare, lo):
        tick()
        # If r>0 and every edge has private vertices, purity is impossible.
        # Take all core vertices and omit one private vertex per edge. Another
        # facet drops one repeated core vertex and restores the omissions in
        # ALL its incident edges, increasing the facet size by at least one.
        if (bare or r == 0) and canonical(bare, r):
            options = []
            for t in range(1 << r):
                tick()
                if not any((t & e) == e for e in bare):
                    options.extend((t, k) for k in range(1 if t else 2, n - r + 1))
            yield bare, options
        for e in range(lo, 1 << r):
            tick()
            # Proper submasks are numerically smaller.
            if pop(e) >= 2 and not any((e & f) == f for f in bare):
                yield from visit(bare + (e,), e + 1)

    yield from visit((), 1)


def cost(n, r):
    # Count block multisets before the exact-r filter by integer unbounded
    # knapsack. Prioritize smaller estimated work, including core-pattern cost.
    total = 0
    for _, options in schemas(n, r):
        tick()
        ways = [1] + [0] * (n - r)
        for _, k in options:
            tick()
            for j in range(k, len(ways)):
                ways[j] += ways[j - k]
        total += sum(ways)
    return total * (1 << r)


def encodings(n, r):
    core = (1 << r) - 1
    for bare, options in schemas(n, r):
        tick()
        seen = twice = 0
        for e in bare:
            twice |= seen & e
            seen |= e
        path = []

        def grow(first, left, seen, twice):
            tick()
            if twice == core:
                # The unused vertices are precisely the cone vertices.
                yield bare, tuple(path)
            if left:
                for j in range(first, len(options)):
                    tick()
                    t, k = options[j]
                    if k <= left:
                        path.append((t, k))
                        yield from grow(j, left - k, seen | t, twice | (seen & t))
                        path.pop()

        yield from grow(0, n - r, seen, twice)


def distances(graph, start, allowed):
    dist = {start: 0}
    queue = deque([start])
    while queue:
        tick()
        u = queue.popleft()
        for v in graph[u]:
            if v not in dist and not (v & ~allowed):
                dist[v] = dist[u] + 1
                queue.append(v)
    return dist


def normal_patterns(graph):
    # All stars are connected iff each pair can be joined in the star of its
    # intersection. Along such a path the omitted core vertices and active
    # private blocks must lie in a|b. Conversely, lift any such pattern path
    # using only endpoint omissions in each block. If two omissions differ,
    # one within-pattern swap reconciles them without leaving the star.
    for a in graph:
        for b in graph:
            tick()
            if a < b and b not in distances(graph, a, a | b):
                return False
    return True


def within_bound(graph, dist, a, b, conflicts, left):
    tick()
    # Along a pattern walk, a conflicting private omission can be changed
    # for free if its block ever becomes inactive. Each conflict persisting
    # throughout costs exactly one additional within-pattern swap. Those
    # swaps can all be postponed to the end. Allow detours, not just geodesics.
    k = pop(conflicts)
    if dist[a] + k <= left:
        return True
    if dist[a] > left or pop(a & ~b) + k > left:
        return False
    return any(within_bound(graph, dist, v, b, conflicts & v, left - 1)
               for v in graph[a])


def search_case(n, r, bare, blocks):
    core = (1 << r) - 1
    patterns = []
    h = None
    for missing in range(1 << r):
        tick()
        if any(not (e & missing) for e in bare):
            continue
        # An active block (all its core present) omits exactly one private
        # vertex in a facet. An inactive one omits none. A missing core
        # vertex is blocked from being added iff some edge misses just it
        # on the core and has all its private vertices present.
        blocked = 0
        x = missing
        for e in bare:
            z = e & missing
            if pop(z) == 1:
                blocked |= z
        for i, (t, _) in enumerate(blocks, r):
            z = t & missing
            if not z:
                x |= 1 << i
            elif pop(z) == 1:
                blocked |= z
        if blocked == missing:
            if h is not None and pop(x) != h:
                return None  # Nonpure.
            h = pop(x)
            patterns.append(x)

    if h is None:
        raise ValueError("encoding has no maximal face")
    if not 2 <= n - h < n:
        return None

    # One symbol per active block, not one state per tuple of omissions.
    # Distinct patterns admit adjacent facets iff their masks differ in two
    # positions; such a step preserves omissions in all jointly active blocks.
    graph = {a: tuple(b for b in patterns if pop(a ^ b) == 2) for a in patterns}
    large = sum(1 << i for i, (_, k) in enumerate(blocks, r) if k > 1)

    def representative(pattern, last):
        omitted = pattern & core
        pos = r
        for i, (_, k) in enumerate(blocks, r):
            if pattern & (1 << i):
                omitted |= 1 << (pos + (k - 1 if last else 0))
            pos += k
        return ((1 << n) - 1) ^ omitted

    # Within one pattern at most h individual omissions need changing.
    for i, b in enumerate(patterns):
        tick()
        dist = distances(graph, b, -1)
        if len(dist) != len(graph):
            return None  # Disconnected empty-face star.
        for a in patterns[:i]:
            tick()
            # Worst endpoints differ in every jointly active nonsingleton
            # block; the same walk costs no more for any other choices.
            if not within_bound(graph, dist, a, b, a & b & large, h):
                if not normal_patterns(graph):
                    return None
                return n - h, representative(a, False), representative(b, True)
    return None


def explicit_family(n, r, bare, blocks):
    # Only for a prospective witness. Stream subsets, not a Cartesian product.
    edges = list(bare)
    pos = r
    for t, k in blocks:
        edges.append(t | (((1 << k) - 1) << pos))
        pos += k
    full = (1 << n) - 1

    def free(s):
        return not any((s & e) == e for e in edges)

    facets = []
    for s in range(full + 1):
        tick()
        if free(s) and not any(free(s | b) for b in bits(full ^ s)):
            if len(facets) >= 252:  # Central binomial coefficient for n=10.
                raise ValueError("facet buffer bound exceeded")
            facets.append(s)
    return facets


def verify(n, d, r, facets, a, b):
    # Independent verifier: takes the explicit family, knows nothing about
    # private blocks, and uses the literal facet adjacency and face stars.
    if not (4 <= n <= 10 and 2 <= d < n and 0 <= r <= 4):
        raise ValueError("candidate outside search domain")
    full = (1 << n) - 1
    covered = 0
    for f in facets:
        tick()
        if f & ~full or pop(f) != d:
            raise ValueError("invalid facet")
        covered |= f
    if covered != full or a not in facets or b not in facets:
        raise ValueError("invalid coverage or endpoints")

    def face(s):
        return any((s & f) == s for f in facets)

    seen = repeated = 0
    length = None
    for s in range(full + 1):
        tick()
        star = [f for f in facets if (s & f) == s]
        if not star:
            # In a downward-closed family, testing all single deletions is
            # equivalent to testing all proper subsets.
            if all(face(s ^ bit) for bit in bits(s)):
                repeated |= seen & s
                seen |= s
            continue
        start = a if s == 0 else star[0]
        dist = {start: 0}
        queue = deque([start])
        while queue:
            tick()
            u = queue.popleft()
            for v in star:
                tick()
                if v not in dist and pop(u & v) == d - 1:
                    dist[v] = dist[u] + 1
                    queue.append(v)
        if len(dist) != len(star):
            raise ValueError("direct verification found a disconnected face star")
        if s == 0:
            length = dist[b]

    if repeated != (1 << r) - 1 or length is None or length <= n - d:
        raise ValueError("direct overlap or distance verification failed")

    def labels(mask):
        return [bit.bit_length() for bit in bits(mask)]  # Labels 1,...,n.

    return {"n": n, "d": d, "facets": [labels(f) for f in facets],
            "repeated_vertices": labels(repeated), "overlap_count": pop(repeated),
            "pair": [labels(a), labels(b)], "pair_distance": length,
            "refutes_tested_cutoffs": [g for g in range(1, 5) if r <= g]}


def main():
    done = [[] for _ in range(5)]
    active = None
    prefix = total = 0
    verifying = False

    def report(status, witness, note):
        checked = ("2<=d<n; cutoff g uses exact counts r=0..g for g=1,2,3,4; "
                   "exhausted n up to relabeling by exact r: " +
                   ", ".join(f"r={r}:{sorted(ns)}" for r, ns in enumerate(done)))
        if active is not None:
            checked += (f"; (n,r)={active}: first {prefix} yielded encodings "
                        "completed in encodings() order")
        checked += f"; {total} encodings completed in total"
        return {"status": status, "checked": checked, "witness": witness, "note": note}

    try:
        # The cited random sample gives no numerical maximum n or d. Extend
        # that evidence by systematic coverage, without assuming any stratum
        # was exhausted by the paper.
        jobs = sorted((cost(n, r), n, r) for n in range(4, 11) for r in range(5))
        for _, n, r in jobs:
            tick()
            active, prefix = (n, r), 0
            for bare, blocks in encodings(n, r):
                tick()
                result = search_case(n, r, bare, blocks)
                if result is not None:
                    verifying = True
                    d, a, b = result
                    witness = verify(n, d, r, explicit_family(n, r, bare, blocks), a, b)
                    prefix += 1
                    total += 1
                    return report("counterexample", witness,
                                  f"This pair refutes every allowed cutoff g >= {r}, "
                                  "but no smaller cutoff.")
                prefix += 1
                total += 1
            done[r].append(n)
            active = None
        return report("none_found", None,
                      "No counterexample exists in the exhausted finite range.")
    except Deadline:
        note = ("Direct verification was interrupted, so no witness is reported."
                if verifying else "No verified counterexample was found before the deadline.")
        return report("none_found", None, note)
    except Exception as exc:
        return report("error", None, f"Search failed with {type(exc).__name__}: {exc}.")


if __name__ == "__main__":
    print(json.dumps(main(), separators=(",", ":")), flush=True)
```
