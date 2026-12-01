```python
import time

DEADLINE = time.monotonic() + 885  # Leave time for unwinding and JSON output.

import json
from itertools import combinations, groupby


class TimeUp(Exception):
    pass


class ProbeLimit(Exception):
    pass


def tick():
    if time.monotonic() >= DEADLINE:
        raise TimeUp


pop = getattr(int, "bit_count", lambda x: bin(x).count("1"))


def indices(mask):
    while mask:
        tick()
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def degree_sequences(length, total, ceiling):
    tick()
    if not length:
        if not total:
            yield ()
        return
    lo = max(1, (total + length - 1) // length)
    hi = min(ceiling, total - (length - 1))
    for d in range(lo, hi + 1):
        tick()
        for tail in degree_sequences(length - 1, total - d, d):
            tick()
            yield (d,) + tail


def connected(a):
    seen = pending = 1
    while pending:
        tick()
        bit = pending & -pending
        new = a[bit.bit_length() - 1] & ~seen
        pending = (pending ^ bit) | new
        seen |= new
    return pop(seen) == len(a)


def canonical(a, degrees):
    # Among degree-descending labelings, keep the lexicographically greatest
    # row-major upper triangle. Cells tie on degree and all preceding rows.
    n = len(a)
    cells = tuple(tuple(g) for _, g in
                  groupby(range(n), key=degrees.__getitem__))
    target = [sum(((a[i] >> j) & 1) << (n - 1 - j)
                  for j in range(i + 1, n)) for i in range(n)]

    def beats(i, cells):
        tick()
        if i + 1 >= n:
            return False
        tried = []
        for v in cells[0]:
            tick()
            # Swapping twins in this cell fixes the already chosen vertices.
            if any(((a[v] ^ a[w]) & ~((1 << v) | (1 << w))) == 0
                   for w in tried):
                continue
            tried.append(v)
            row = 0
            refined = []
            for cell in cells:
                ones = tuple(w for w in cell if a[v] & (1 << w))
                zeros = tuple(w for w in cell if w != v and not a[v] & (1 << w))
                # For fixed v, putting neighbors first in each cell maximizes
                # this row without changing any preceding row.
                row = ((row << len(ones)) | ((1 << len(ones)) - 1)) << len(zeros)
                if ones:
                    refined.append(ones)
                if zeros:
                    refined.append(zeros)
            if row > target[i] or (row == target[i] and beats(i + 1, refined)):
                return True
        return False

    return not beats(0, cells)


def graphs(degrees):
    n = len(degrees)
    a = [0] * n

    def rows(i):
        tick()
        if i == n:
            if connected(a) and canonical(a, degrees):
                yield tuple(a)
            return
        need = degrees[i] - pop(a[i])
        if not 0 <= need <= n - 1 - i:
            return
        forced = tied = 0
        optional = []
        for j in range(i + 1, n):
            rem = degrees[j] - pop(a[j])
            if not 0 <= rem <= n - 1 - i:
                return
            if rem == n - 1 - i:
                forced |= 1 << j
            elif rem:
                optional.append(1 << j)
            if j > i + 1 and degrees[j] == degrees[j - 1] and a[j] == a[j - 1]:
                tied |= 1 << j

        take = need - pop(forced)
        if not 0 <= take <= len(optional):
            return
        for extra in combinations(optional, take):
            tick()
            row = forced | sum(extra)
            # Within a tied block a canonical row has its ones first.
            if row & tied & ~(row << 1):
                continue
            a[i] ^= row
            for j in indices(row):
                a[j] ^= 1 << i
            yield from rows(i + 1)
            for j in indices(row):
                a[j] ^= 1 << i
            a[i] ^= row

    yield from rows(0)


def paint(h, k, clique, budget):
    # Exact coloring of a conflict graph when budget is None. A clique's
    # colors can be fixed, and only one as-yet-unused color need be tried.
    m = len(h)
    left = ((1 << m) - 1) ^ clique
    domains = [(1 << k) - 1] * m
    colors = [-1] * m
    if pop(clique) > k:
        return None
    for c, v in enumerate(indices(clique)):
        colors[v] = c
        for w in indices(h[v] & left):
            domains[w] &= ~(1 << c)

    def visit(left, used, domains):
        nonlocal budget
        tick()
        if budget is not None:
            if budget == 0:
                raise ProbeLimit
            budget -= 1
        if not left:
            return tuple(colors)
        v = min(indices(left), key=lambda w: (pop(domains[w]), -pop(h[w] & left)))
        rest = left ^ (1 << v)
        options = domains[v] & ((1 << min(k, used + 1)) - 1)
        for c in indices(options):
            tick()
            new = domains.copy()
            for w in indices(h[v] & rest):
                new[w] &= ~(1 << c)
            colors[v] = c
            answer = visit(rest, max(used, c + 1), new)
            if answer is not None:
                return answer
        return None

    return visit(left, pop(clique), domains)


def solve(n, edges, k):
    stars = [0] * n
    for i, (u, v) in enumerate(edges):
        stars[u] |= 1 << i
        stars[v] |= 1 << i
    near = tuple((stars[u] | stars[v]) ^ (1 << i)
                 for i, (u, v) in enumerate(edges))

    # Strict reading: a rich edge does not witness itself. Only edges with
    # an open neighbor need a witness; unused palette colors are permitted.
    need = sum(1 << i for i, row in enumerate(near) if row)
    allowed = (1 << len(edges)) - 1
    seed = 0
    for r, row in enumerate(near):
        tick()
        if all((row & ~(near[e] | (1 << e))) == 0 for e in indices(row)):
            # Properness already implies richness of r.
            need &= ~row
            allowed &= ~(1 << r)
            clique = row | (1 << r)
            if pop(clique) > pop(seed):
                seed = clique

    def covers(h, need, allowed, seed):
        tick()
        if not need:
            yield h, seed
            return
        options = min((near[e] & allowed for e in indices(need)), key=pop)

        def cost(r):
            row = near[r]
            gain = pop(need & row)
            added = sum(pop(row & ~(h[e] | (1 << e))) for e in indices(row))
            return (64 * added // gain, -gain, r)

        # Any solution has a rich witness among these options. Branch on
        # the first selected one; later branches need not select earlier ones.
        for r in sorted(indices(options), key=cost):
            tick()
            allowed &= ~(1 << r)
            row = near[r]
            new = list(h)
            for e in indices(row):
                new[e] |= row ^ (1 << e)
            clique = row | (1 << r)
            yield from covers(new, need & ~row, allowed,
                              clique if pop(clique) > pop(seed) else seed)

    # Try several cheap positive-certificate probes before spending unbounded
    # search on one rich set. No probe failure is used as evidence of UNSAT.
    for budget in (64, None):
        for j, (h, clique) in enumerate(covers(near, need, allowed, seed)):
            tick()
            try:
                ans = paint(h, k, clique, budget)
            except ProbeLimit:
                ans = None
            if ans is not None:
                return ans
            if budget is not None and j == 23:
                break
    return None


def direct_neighbors(edges):
    return [tuple(j for j, (u, v) in enumerate(edges)
                  if j != i and (u in edge or v in edge))
            for i, edge in enumerate(edges)]


def valid_coloring(edges, colors, k):
    tick()
    if len(colors) != len(edges) or not all(0 <= c < k for c in colors):
        return False
    near = direct_neighbors(edges)
    rich = [len({colors[j] for j in row}) == len(row) for row in near]
    return all(all(colors[i] != colors[j] for j in row)
               and (not row or any(rich[j] for j in row))
               for i, row in enumerate(near))


def verify_domain(n, edges, k):
    if n < 1:
        return False
    neighbors = [set() for _ in range(n)]
    for u, v in edges:
        tick()
        if not (0 <= u < v < n) or v in neighbors[u]:
            return False
        neighbors[u].add(v)
        neighbors[v].add(u)
    seen = {0}
    stack = [0]
    while stack:
        tick()
        new = neighbors[stack.pop()] - seen
        stack.extend(new)
        seen.update(new)
    ds = [len(s) for s in neighbors]
    if len(seen) != n or max(ds) < 2 or k != 2 * max(ds) - 1:
        return False
    if n in (4, 7) and all(d == 2 for d in ds):
        return False
    if n in (4, 6) and all(d == n - 1 for d in ds):
        return False
    # A simple 4-regular graph on six vertices is the complement of a
    # perfect matching, hence exactly K_{2,2,2} up to isomorphism.
    return not (n == 6 and all(d == 4 for d in ds))


def independently_unsat(n, edges, k):
    # Rebuild from the edge list. Assign actual colors, not sets of rich
    # witnesses or colorings of auxiliary conflict graphs.
    if not verify_domain(n, edges, k):
        raise ValueError("candidate failed the independent domain check")
    near = direct_neighbors(edges)
    colors = [-1] * len(edges)
    star = max((tuple(i for i, e in enumerate(edges) if v in e)
                for v in range(n)), key=len)
    for c, i in enumerate(star):
        colors[i] = c

    def has_completion(used):
        tick()
        seen = []
        possibly_rich = []
        for row in near:
            tick()
            assigned = [colors[j] for j in row if colors[j] >= 0]
            s = set(assigned)
            seen.append(s)
            possibly_rich.append(len(s) == len(assigned))

        forced_rich = set()
        for row in near:
            tick()
            if row:
                live = [j for j in row if possibly_rich[j]]
                if not live:
                    return False
                if len(live) == 1:
                    forced_rich.add(live[0])

        best = None
        options = ()
        for i, row in enumerate(near):
            tick()
            if colors[i] >= 0:
                continue
            banned = seen[i].copy()  # Properness.
            for j in row:
                if j in forced_rich:
                    banned.update(seen[j])
            # All never-used color names are interchangeable.
            choices = tuple(c for c in range(min(k, used + 1)) if c not in banned)
            if not choices:
                return False
            if best is None or (len(choices), -len(row)) < (len(options), -len(near[best])):
                best, options = i, choices
        if best is None:
            # At a full assignment, "possibly rich" is exactly "rich".
            return True
        for c in options:
            tick()
            colors[best] = c
            if has_completion(max(used, c + 1)):
                return True
            colors[best] = -1
        return False

    return not has_completion(len(star))


def run():
    pair = (4, 3)
    prefix = total = 0
    verifying = False

    def result(status, note, witness=None, finished=False):
        scope = ("connected simple nonexceptional isomorphism classes with "
                 "4 <= n <= 9 and maximum degree >= 3")
        if finished:
            checked = f"All {total} {scope}."
        else:
            checked = (f"Among {scope}: all with (n, edge count) lexicographically "
                       f"less than {pair}, plus the first {prefix} eligible classes "
                       f"at {pair} in this script's degree-sequence/row-combination "
                       f"order; {total} classes checked.")
        return dict(status=status, checked=checked, witness=witness, note=note)

    try:
        # Delta=2 is already proved; a simple graph with Delta>=3 has n>=4.
        for n in range(4, 10):
            for m in range(n - 1, n * (n - 1) // 2 + 1):
                pair, prefix = (n, m), 0
                tick()
                for ds in degree_sequences(n, 2 * m, n - 1):
                    tick()
                    if ds[0] < 3:
                        continue
                    if n in (4, 6) and ds[-1] == n - 1:
                        continue
                    if n == 6 and ds == (4,) * 6:
                        continue
                    k = 2 * ds[0] - 1
                    for a in graphs(ds):
                        tick()
                        edges = tuple((u, v) for u, row in enumerate(a)
                                      for v in indices(row) if u < v)
                        colors = solve(n, edges, k)
                        if colors is None:
                            verifying = True
                            if not independently_unsat(n, edges, k):
                                raise ValueError("independent search found a coloring")
                            prefix += 1
                            total += 1
                            return result("counterexample",
                                          "Independent direct coloring search verified UNSAT.",
                                          {"n": n, "edges": edges, "palette_size": k})
                        if not valid_coloring(edges, colors, k):
                            raise ValueError("positive certificate failed direct checking")
                        prefix += 1
                        total += 1
        return result("none_found", "Every eligible class admitted a coloring.", finished=True)
    except TimeUp:
        note = ("Time expired during independent verification, so the candidate is not counted."
                if verifying else "The wall-time guard stopped the search at the stated prefix.")
        return result("none_found", note)
    except Exception as exc:
        return result("error", f"Search stopped with {type(exc).__name__}: {exc}.")


if __name__ == "__main__":
    print(json.dumps(run(), separators=(",", ":")))
```
