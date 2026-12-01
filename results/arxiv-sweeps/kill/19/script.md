```python
import time

DEADLINE = time.monotonic() + 875  # Reserve time for verification and output.

import json
from collections import deque


pop = getattr(int, "bit_count", lambda x: bin(x).count("1"))


class TimeUp(Exception):
    pass


class QuotaUp(Exception):
    pass


class Meter:
    def __init__(self, quota):
        self.quota = quota
        self.used = 0

    def tick(self):
        if time.monotonic() >= DEADLINE:
            raise TimeUp
        if self.used >= self.quota:
            raise QuotaUp
        self.used += 1


def cases():
    for v in range(3, 65):
        # lambda = k-1 would make each connected component a clique.
        # Thus a violation needs distance >= 3, with disjoint closed
        # neighborhoods at the ends. In particular 2*(k+1) <= v.
        for k in range(3, v // 2):
            if v * k % 2:
                continue
            for lam in range(2, k - 1):
                # Each neighborhood induces a lam-regular graph, and each
                # triangle is counted six times by v*k*lam.
                if k * lam % 2 or v * k * lam % 6:
                    continue
                h = 2 * k // (lam + 2) + 1
                # On a geodesic a-b-c-d, the mu neighbors of c shared with
                # a are disjoint from d and the lam shared with d.
                for mu in range(3, min(lam + 1, k - lam - 1) + 1):
                    s2, rem = divmod(k * (k - lam - 1), mu)
                    if rem:
                        continue
                    # Count edges leaving the first sphere: every second
                    # sphere has size s2. Pack disjoint balls on the geodesic.
                    b1, b2 = k + 1, k + 1 + s2
                    if (1 + h // 3) * b1 > v or (1 + h // 5) * b2 > v:
                        continue
                    if h >= 4 and b1 + b2 > v:
                        continue
                    yield v, k, lam, mu


def path_seeds(v, k, lam, mu, h, tick):
    # Label an h-edge geodesic 0,...,h. An outside vertex can touch
    # only a subset of three consecutive path vertices. Once the counts
    # of the consecutive triples are fixed, all other counts are forced.
    def generate(triples):
        tick()
        if len(triples) < h - 1:
            prev = triples[-1] if triples else 0
            for t in range(min(mu - 1, lam - prev) + 1):
                yield from generate(triples + (t,))
            return
        if triples > triples[::-1]:
            return  # The opposite orientation is searched.

        groups = []
        singles = [k - 1] + [k - 2] * (h - 1) + [k - 1]

        def put(mask, count):
            if count:
                groups.append((mask, count))
                bits = mask
                while bits:
                    bit = bits & -bits
                    singles[bit.bit_length() - 1] -= count
                    bits -= bit

        for i, t in enumerate(triples):
            put(7 << i, t)
            # The middle path vertex is already one common neighbor.
            put(5 << i, mu - 1 - t)
        padded = (0,) + triples + (0,)
        for i in range(h):
            put(3 << i, lam - padded[i] - padded[i + 1])

        if min(singles) < 0:
            return
        groups.extend((1 << i, c) for i, c in enumerate(singles) if c)
        empty = v - h - 1 - sum(c for _, c in groups)
        if empty < 0:
            return
        if empty:
            groups.append((0, empty))

        rows = [0] * (h + 1)
        for i in range(h):
            rows[i] |= 1 << (i + 1)
            rows[i + 1] |= 1 << i

        # A cell is (first label, size, adjacency mask to completed rows).
        cells = []
        start = h + 1
        for sig, size in sorted(groups, key=lambda g: (-pop(g[0]), g[1], g[0])):
            block = ((1 << size) - 1) << start
            for i in range(h + 1):
                if sig & (1 << i):
                    rows[i] |= block
            cells.append((start, size, sig))
            start += size
        yield tuple(rows), cells

    yield from generate(())


def count_solutions(lo, hi, constraints, tick):
    # Each constraint allows one or two integer values of a subset sum.
    while True:
        tick()
        changed = False
        for indices, targets in constraints:
            low = sum(lo[i] for i in indices)
            high = sum(hi[i] for i in indices)
            allowed = [t for t in targets if low <= t <= high]
            if not allowed:
                return
            a, b = min(allowed), max(allowed)
            for i in indices:
                x = max(lo[i], a - (high - hi[i]))
                y = min(hi[i], b - (low - lo[i]))
                if x > y:
                    return
                if x != lo[i] or y != hi[i]:
                    lo[i], hi[i] = x, y
                    changed = True
        if not changed:
            break

    free = [i for i in range(len(lo)) if lo[i] != hi[i]]
    if not free:
        yield lo
        return
    j = min(free, key=lambda i: hi[i] - lo[i])
    for value in range(lo[j], hi[j] + 1):
        left, right = lo.copy(), hi.copy()
        left[j] = right[j] = value
        yield from count_solutions(left, right, constraints, tick)


def span(mask):
    return mask.bit_length() - (mask & -mask).bit_length()


def connected_at_distance(rows, h):
    # Bitset BFS on the completed matrix.
    frontier = seen = 1
    level, target_distance = 0, -1
    while frontier:
        if frontier & (1 << h):
            target_distance = level
        neighbors = 0
        while frontier:
            bit = frontier & -frontier
            neighbors |= rows[bit.bit_length() - 1]
            frontier -= bit
        frontier = neighbors & ~seen
        seen |= frontier
        level += 1
    return pop(seen) == len(rows) and target_distance == h


def search(case, tick):
    v, k, lam, mu = case
    h = 2 * k // (lam + 2) + 1
    path_mask = (1 << (h + 1)) - 1

    def extend(rows, cells):
        tick()
        u = len(rows)
        if u == v:
            return rows if connected_at_distance(rows, h) else None

        start, size, past = cells[0]
        tail = cells[1:]
        if size > 1:
            tail = [(start + 1, size - 1, past)] + tail
        need = k - pop(past)
        if not 0 <= need <= v - u - 1:
            return None

        touch = past & path_mask
        lo, hi = [], []
        for _, size, sig in tail:
            # For an edge choice e between u and a vertex of this cell,
            # bound their final common count by intersecting the two
            # remaining neighbor sets in a universe of v-u-2 vertices.
            base = pop(past & sig)
            other_need = k - pop(sig)
            width = span(touch | (sig & path_mask))
            possible = []
            for e in (0, 1):
                a, b, room = need - e, other_need - e, v - u - 2
                if not (0 <= a <= room and 0 <= b <= room):
                    possible.append(False)
                    continue
                low = base + max(0, a + b - room)
                high = base + min(a, b)
                if e:
                    possible.append(width <= 3 and low <= lam <= high)
                else:
                    possible.append(low == 0 or (width <= 4 and low <= mu <= high))
            if not any(possible):
                return None
            lo.append(0 if possible[0] else size)
            hi.append(size if possible[1] else 0)

        constraints = [(tuple(range(len(tail))), (need,))]
        for p, row in enumerate(rows):
            base = pop(past & row)
            if past & (1 << p):
                targets = (lam - base,)
            else:
                # A distance-two connection must not shorten the geodesic.
                if p <= h:
                    far = span(touch | (1 << p)) > 3
                else:
                    far = span(touch | (row & path_mask)) > 4
                targets = (-base,) if far else (-base, mu - base)
            indices = tuple(i for i, (_, _, sig) in enumerate(tail)
                            if sig & (1 << p))
            constraints.append((indices, targets))

        for counts in count_solutions(lo, hi, constraints, tick):
            row, new_cells = past, []
            for (first, size, sig), t in zip(tail, counts):
                # Members of a cell have identical columns on the fixed
                # rows. Relabeling them puts the t chosen neighbors first.
                if t:
                    row |= ((1 << t) - 1) << first
                    new_cells.append((first, t, sig | (1 << u)))
                if t < size:
                    new_cells.append((first + t, size - t, sig))
            hit = extend(rows + (row,), new_cells)
            if hit is not None:
                return hit
        return None

    for rows, cells in path_seeds(v, k, lam, mu, h, tick):
        hit = extend(rows, cells)
        if hit is not None:
            return hit
    return None


def verify(adjacency, case):
    # Independent verifier: ordinary sets, explicit neighbor lists, and
    # queue BFS from every vertex. No search cells or bitset distances.
    v, k, lam, mu = case
    if len(adjacency) != v or not (0 < k < v - 1 and 3 <= mu <= lam + 1):
        raise ValueError("invalid witness parameters")
    nbr = [set(row) for row in adjacency]
    for x, row in enumerate(adjacency):
        if len(row) != k or len(nbr[x]) != k or x in nbr[x]:
            raise ValueError("degree, duplicate, or loop in witness")
        if any(not 0 <= y < v or x not in nbr[y] for y in row):
            raise ValueError("invalid or asymmetric witness edge")

    diameter, pair = -1, None
    for x in range(v):
        dist = [-1] * v
        dist[x] = 0
        queue = deque([x])
        while queue:
            u = queue.popleft()
            for y in nbr[u]:
                if dist[y] == -1:
                    dist[y] = dist[u] + 1
                    queue.append(y)
        if -1 in dist:
            raise ValueError("disconnected witness")
        for y in range(x + 1, v):
            d = dist[y]
            common = len(nbr[x].intersection(nbr[y]))
            if d == 1 and common != lam:
                raise ValueError("adjacent common-neighbor count failed")
            if d == 2 and common != mu:
                raise ValueError("distance-two common-neighbor count failed")
            if d > diameter:
                diameter, pair = d, [x, y]

    if diameter * (lam + 2) <= 2 * k:
        raise ValueError("direct diameter check did not refute the bound")
    return {
        "adjacency_list": adjacency,
        "parameters": {"v": v, "k": k, "lambda": lam, "mu": mu},
        "pair": pair, "distance": diameter, "diameter": diameter,
    }


def ranges(ids):
    runs = []
    for i in ids:
        if runs and i == runs[-1][1] + 1:
            runs[-1][1] = i
        else:
            runs.append([i, i])
    return ",".join(str(a) if a == b else f"{a}-{b}" for a, b in runs)


def coverage(jobs, done, used):
    through = min((c[0] for i, c in enumerate(jobs) if i not in done),
                  default=65) - 1
    groups = {}
    for i in range(len(jobs)):
        key = "exhausted" if i in done else f"prefix {used[i]}"
        groups.setdefault(key, []).append(i)
    detail = "; ".join(f"{key}: {ranges(ids)}" for key, ids in groups.items())
    return (
        f"Exhaustive for violations with 3<=mu<=lambda+1 at orders 1..{through}; "
        f"scalar exclusions in cases() applied through order 64. The {len(jobs)} "
        "surviving (v,k,lambda,mu) tuples have zero-based lexicographic IDs; "
        "prefix lengths count admitted tick() calls in the deterministic DFS "
        f"from its start, not summed across restarts. {detail}"
    )


def main():
    jobs = list(cases())
    done, used = set(), [0] * len(jobs)
    status, witness = "none_found", None
    note = "The finite search exhausted all eligible orders through 64 without a refutation."
    try:
        # Increasing work caps finish cheap cases first without letting one
        # hard low-order tuple consume the entire search on its first visit.
        quota = 32
        while len(done) < len(jobs) and witness is None:
            for i, case in enumerate(jobs):
                if i in done:
                    continue
                meter = Meter(quota)
                try:
                    rows = search(case, meter.tick)
                except QuotaUp:
                    continue
                finally:
                    used[i] = max(used[i], meter.used)
                if rows is None:
                    done.add(i)
                    continue
                adjacency = [[y for y in range(len(rows)) if row & (1 << y)]
                             for row in rows]
                witness = verify(adjacency, case)
                status = "counterexample"
                note = "Independent all-pairs verification confirms the refutation on the zero-based adjacency list."
                break
            quota *= 8
    except TimeUp:
        note = "The wall-time guard stopped the search without a verified refutation."
    except Exception as exc:
        status, witness = "error", None
        note = f"Search aborted with {type(exc).__name__}: {exc}."

    print(json.dumps({"status": status, "checked": coverage(jobs, done, used),
                      "witness": witness, "note": note}, separators=(",", ":")))


if __name__ == "__main__":
    main()
```
