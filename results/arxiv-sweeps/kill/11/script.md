```python
import time

START = time.monotonic()
deadline = START + 865

import json
from itertools import combinations


class Cutoff(Exception):
    pass


def clock():
    if time.monotonic() >= deadline:
        raise Cutoff


pop = getattr(int, "bit_count", lambda x: bin(x).count("1"))


def vertices(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def add(g, i, j):
    g[i] |= 1 << j
    g[j] |= 1 << i


def drop(g, i, j):
    g[i] &= ~(1 << j)
    g[j] &= ~(1 << i)


def ends(g, active, start, goals, one=False):
    """Endpoints in goals reachable by a spanning path of active from start."""
    clock()
    left = active ^ (1 << start)
    goals &= left
    if not goals:
        return 0
    stack = [(start, left)]
    seen = set()
    found = steps = 0
    while stack:
        i, left = stack.pop()
        steps += 1
        if steps % 512 == 0:
            clock()
        possible = left & goals
        if not possible:
            continue
        moves = g[i] & left
        if left == (left & -left):
            if moves:
                found |= left
                goals ^= left
                if one or not goals:
                    return found
            continue
        if possible == (possible & -possible):
            moves &= ~possible  # The only possible endpoint must be visited last.
        if not moves:
            continue
        key = left * len(g) + i
        if key in seen:
            continue
        if len(seen) < 65536:
            seen.add(key)
        while moves:
            bit = moves & -moves
            moves ^= bit
            stack.append((bit.bit_length() - 1, left ^ bit))
    return found


def cycle(g, active):
    clock()
    best = len(g) + 1
    root = -1
    forced = 0
    for v in vertices(active):
        degree = pop(g[v] & active)
        if degree < 2:
            return False
        if degree == 2:
            forced |= 1 << v
        if degree < best:
            root, best = v, degree
    if any(pop(g[v] & forced) > 2 for v in vertices(active)):
        return False
    neighbors = g[root] & active
    rest = active ^ (1 << root)
    while neighbors & (neighbors - 1):
        bit = neighbors & -neighbors
        neighbors ^= bit
        if ends(g, rest, bit.bit_length() - 1, neighbors, one=True):
            return True
    return False


def seeds(n):
    # Delete a cubic corner a. Label a Hamiltonian cycle of G-a by 0,...,m-1.
    # No two neighbors of a are consecutive on it, or a could be inserted.
    # Rotation and reversal can sort the three cyclic gaps between its neighbors.
    m = n - 1
    for p in range(2, m // 3 + 1):
        for q in range(p, (m - p) // 2 + 1):
            r = m - p - q
            neighbors = (0, p, p + q)
            ns = set(neighbors)
            autos = []
            for shift in neighbors:
                for sign in (-1, 1):
                    perm = [(shift + sign * i) % m for i in range(m)]
                    if {perm[i] for i in neighbors} == ns:
                        autos.append(perm)
            for b, d in combinations(neighbors, 2):
                for c in range(m):
                    if c in ns:
                        continue
                    if any((min(t[b], t[d]), max(t[b], t[d]), t[c]) < (b, d, c)
                           for t in autos):
                        continue
                    for target in ("ac", "bd"):
                        yield p, q, r, b, c, d, target


def search_seed(n, seed, progress):
    p, q, _, b, c, d, target = seed
    a, z = n - 1, n
    ns = (0, p, p + q)
    s, t, u, v = (a, c, b, d) if target == "ac" else (b, d, a, c)
    full = (1 << n) - 1
    augmented = (full ^ (1 << u) ^ (1 << v)) | (1 << z)

    low = [0] * (n + 1)
    for i in range(a):
        add(low, i, (i + 1) % a)
    for i in ns:
        add(low, a, i)
    add(low, b, c)
    add(low, d, c)
    add(low, z, s)
    add(low, z, t)
    if cycle(low, full) or cycle(low, augmented):
        return None

    high = low[:]
    for i, j in combinations(range(a), 2):
        # A cubic vertex cannot lie on a triangle: deleting one triangle
        # neighbor forces the edge to the other, into which one can reinsert it.
        if i not in ns or j not in ns:
            add(high, i, j)

    maxdeg = (n - 1) // 2  # Neighbors of x are nonconsecutive on a cycle of G-x.

    def walk(lo, upper):
        clock()
        progress[0] += 1
        hi = upper[:]
        deg = [pop(lo[i] & full) for i in range(n)]
        if max(deg) > maxdeg:
            return None
        for i in range(n):
            if deg[i] == maxdeg:
                for j in vertices(hi[i] & ~lo[i]):
                    drop(hi, i, j)

        # Both forbidden cycles are absent in lo. Adding ij creates such a
        # cycle exactly when the corresponding lower graph has an i-j path
        # spanning its active vertices. Exclude all such additions at once.
        for i in range(a):
            free = (hi[i] & ~lo[i]) & (-2 << i)
            if not free:
                continue
            bad = ends(lo, full, i, free)
            if augmented & (1 << i):
                bad |= ends(lo, augmented, i, free & ~bad)
            for j in vertices(bad):
                drop(hi, i, j)

        cap = [pop(hi[i] & full) for i in range(n)]
        need = [3] * n
        for i in range(n):
            nb = lo[i] & full
            if any(lo[j] & nb for j in vertices(nb)):
                need[i] = 4
        # If both requested endpoints are cubic, deleting u forces both
        # edges to v in a deletion cycle; cutting out v gives the desired path.
        if cap[s] == 3:
            need[t] = 4
        if cap[t] == 3:
            need[s] = 4
        if any(cap[i] < need[i] for i in range(n)):
            return None

        short = [i for i in range(n) if deg[i] < need[i]]
        failed = None
        for x in range(a):  # G-a already contains the rim.
            active = full ^ (1 << x)
            if not short and failed is None:
                if cycle(lo, active):
                    continue
                failed = x
            # Even in a completion, a deletion cycle cannot use an edge
            # between two known neighbors of x: inserting x would close G.
            optimistic = hi[:]
            nb = lo[x] & full
            for j in vertices(nb):
                optimistic[j] &= ~nb
            if not cycle(optimistic, active):
                return None

        if short:
            i = min(short, key=lambda j: (cap[j] - need[j], cap[j] - deg[j], j))
            choices = [(i, j) for j in vertices(hi[i] & ~lo[i])]
            required = need[i] - deg[i]
        elif failed is None:
            return lo
        else:
            # Grow a non-Hamiltonian envelope for the failed deletion. Every
            # successful completion must use at least one edge rejected here.
            active = full ^ (1 << failed)
            envelope = lo[:]
            choices = []
            for i in vertices(active):
                free = hi[i] & ~lo[i] & active & (-2 << i)
                for j in vertices(free):
                    if ends(envelope, active, i, 1 << j, one=True):
                        choices.append((i, j))
                    else:
                        add(envelope, i, j)
            required = 1

        # Disjoint branches according to the first present edge in choices.
        for k in range(len(choices) - required + 1):
            i, j = choices[k]
            child = lo[:]
            add(child, i, j)
            result = walk(child, hi)
            if result is not None:
                return result
            drop(hi, i, j)
        return None

    return walk(low, high)


def direct_route(adj, vs, start, finish):
    """Independent subset DP, returning an explicit path or closed cycle."""
    clock()
    middle = [v for v in vs if v != start and v != finish]
    k = len(middle)
    initial = 1 << k

    def predecessors(v):
        return ((initial if start in adj[v] else 0) |
                sum(1 << j for j, w in enumerate(middle) if w in adj[v]))

    pred = [predecessors(v) for v in middle]
    reach = [0] * initial
    reach[0] = initial
    for mask in range(1, initial):
        if mask % 256 == 0:
            clock()
        bits = mask
        last = 0
        while bits:
            bit = bits & -bits
            bits ^= bit
            if reach[mask ^ bit] & pred[bit.bit_length() - 1]:
                last |= bit
        reach[mask] = last

    mask = initial - 1
    possible = reach[mask] & predecessors(finish)
    if not possible:
        return None
    backwards = []
    while mask:
        bit = possible & -possible
        j = bit.bit_length() - 1
        backwards.append(middle[j])
        mask ^= bit
        possible = reach[mask] & pred[j]
    return [start] + backwards[::-1] + [finish]


def verify(n, seed, graph):
    _, _, _, b, c, d, target = seed
    a = n - 1
    edges = [[i, j] for i, j in combinations(range(n), 2) if graph[i] & (1 << j)]
    adj = [set() for _ in range(n)]
    for i, j in edges:
        adj[i].add(j)
        adj[j].add(i)
    square = [a, b, c, d]
    if (len(set(square)) != 4 or len(adj[a]) != 3 or
            any(square[(i + 1) % 4] not in adj[w] for i, w in enumerate(square))):
        raise ValueError("invalid cubic-rooted square")

    vs = list(range(n))
    if direct_route(adj, vs, 0, 0) is not None:
        raise ValueError("input has a Hamiltonian cycle")
    deletion_cycles = []
    for x in vs:
        rest = [w for w in vs if w != x]
        tour = direct_route(adj, rest, rest[0], rest[0])
        if (tour is None or tour[0] != tour[-1] or len(tour) != n or
                set(tour[:-1]) != set(rest) or
                any(j not in adj[i] for i, j in zip(tour, tour[1:]))):
            raise ValueError("invalid vertex-deletion certificate")
        deletion_cycles.append(tour)

    s, t, u, v = (a, c, b, d) if target == "ac" else (b, d, a, c)
    rest = [w for w in vs if w not in (u, v)]
    if direct_route(adj, rest, s, t) is not None:
        raise ValueError("requested path exists")
    aug = [nb.copy() for nb in adj] + [{s, t}]
    aug[s].add(n)
    aug[t].add(n)
    if direct_route(aug, rest + [n], n, n) is not None:
        raise ValueError("augmented graph has a Hamiltonian cycle")
    return {
        "n": n, "edges": edges, "square": square,
        "has_hamiltonian_cycle": False, "cycle_after_deleting_vertex": deletion_cycles,
        "deleted": [u, v], "required_endpoints": [s, t],
        "fresh_vertex": n, "augmented_has_hamiltonian_cycle": False,
    }


def main():
    global deadline
    # Orders below seven cannot accommodate the square and the three
    # nonconsecutive neighbors on the Hamiltonian rim of a cubic deletion.
    through = 6
    n = done = total = 0
    seed = witness = None
    progress = [0]
    verifying = False
    status = "none_found"
    note = "The bounded exhaustive search found no counterexample."
    try:
        for n in range(7, 19):
            jobs = list(seeds(n))
            total, done = len(jobs), 0
            for seed in jobs:
                progress[0] = 0
                candidate = search_seed(n, seed, progress)
                if candidate is not None:
                    verifying = True
                    deadline = START + 888
                    witness = verify(n, seed, candidate)
                    status = "counterexample"
                    note = "Independent subset DP verified hypohamiltonicity and the missing opposite-corner path."
                    break
                done += 1
            if witness is not None:
                break
            through, seed = n, None
    except Cutoff:
        if verifying:
            status = "error"
            note = "Independent verification timed out, so no witness is reported."
        else:
            note = "The wall-clock cutoff stopped the search without a verified counterexample."
    except Exception as exc:
        status, witness = "error", None
        note = "Computation failed with {}: {}.".format(type(exc).__name__, exc)

    checked = ("All simple graph orders n <= {} for both missing-path directions "
               "at every qualifying square, up to relabeling").format(through)
    if n > through:
        checked += "; n={}: first {} of {} seeds in seeds(n) order exhausted".format(
            n, done, total)
        if seed is not None:
            checked += ("; unfinished seed (rim gaps p,q,r; b,c,d; target)={}, "
                        "{} DFS nodes entered, not counted as exhausted").format(
                            seed, progress[0])
    print(json.dumps({"status": status, "checked": checked,
                      "witness": witness, "note": note}, separators=(",", ":")))


if __name__ == "__main__":
    main()
```
