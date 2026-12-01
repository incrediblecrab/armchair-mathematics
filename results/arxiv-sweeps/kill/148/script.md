```python
import time
START = time.monotonic()

import json
from functools import lru_cache
from itertools import combinations

N = 8
V = range(N)
LIMIT = 16
BITS = LIMIT.bit_length()
MASK = (1 << BITS) - 1
UNIT = tuple(1 << (BITS * v) for v in V)
MULTIPLE = (MASK - 1) * sum(UNIT)
CACHE_CAP = 180_000
deadline = START + 835  # Reserve time for independent verification and output.
popcount = getattr(int, "bit_count", lambda x: bin(x).count("1"))


class TimeUp(Exception):
    pass


def tick():
    if time.monotonic() >= deadline:
        raise TimeUp


# Column j has bit i set iff i < j and {i,j} is an edge. Use the
# lexicographically greatest column tuple among all vertex orders.
def canonical(adj, columns):
    n = len(adj)
    twins = [1 << i for i in range(n)]
    for i in range(n):
        for j in range(i):
            pair = (1 << i) | (1 << j)
            if (adj[i] ^ adj[j]) & ~pair == 0:
                twins[i] |= 1 << j
                twins[j] |= 1 << i

    def larger(depth, unused, marks):
        tick()
        tied = 0
        for v in range(n):
            if unused & (1 << v):
                if marks[v] > columns[depth]:
                    return True
                if marks[v] == columns[depth]:
                    tied |= 1 << v
        if depth + 1 == n:
            return False
        while tied:
            tick()
            bit = tied & -tied
            v = bit.bit_length() - 1
            # Swapping unused twins fixes the entire chosen prefix.
            tied &= ~twins[v]
            next_marks = tuple(
                marks[w] | (((adj[v] >> w) & 1) << depth) for w in range(n)
            )
            if larger(depth + 1, unused ^ bit, next_marks):
                return True
        return False

    return not larger(0, (1 << n) - 1, (0,) * n)


def graph_classes(edge_count):
    # Every prefix of a greatest ordering is greatest on its induced graph.
    # In a connected graph its next column is nonzero: some unused vertex
    # touches the prefix and would beat a zero column. Thus no seen-set is needed.
    def extend(adj, columns, used):
        tick()
        k = len(adj)
        if k == N:
            if used == edge_count:
                yield columns, adj
            return
        max_after = N * (N - 1) // 2 - k * (k + 1) // 2
        min_after = N - k - 1
        lo = max(1, edge_count - used - max_after)
        hi = min(k, edge_count - used - min_after)
        if lo > hi:
            return
        for col in range(1, 1 << k):
            tick()
            d = popcount(col)
            if lo <= d <= hi:
                child = tuple(
                    row | (((col >> i) & 1) << k) for i, row in enumerate(adj)
                ) + (col,)
                code = columns + (col,)
                if canonical(child, code):
                    yield from extend(child, code, used + d)

    yield from extend((0,), (0,), 0)


def distant_if_eligible(adj):
    """None outside the domain; otherwise whether some distance is at least 4."""
    for root in V:
        tick()
        dist = [-1] * N
        dist[root] = 0
        queue = [root]
        odd = False
        for v in queue:
            tick()
            for w in V:
                if adj[v] & (1 << w):
                    if dist[w] < 0:
                        dist[w] = dist[v] + 1
                        queue.append(w)
                    elif dist[w] == dist[v]:
                        odd = True
        if root == 0 and (len(queue) != N or not odd):
            return None
        if max(dist) >= 4:
            return True
    return False


def make_solver(adj):
    moves = tuple(
        ((MASK - 1) * UNIT[v], 2 * UNIT[v],
         tuple(UNIT[w] for w in V if adj[v] & (1 << w)))
        for v in V
    )

    @lru_cache(maxsize=CACHE_CAP)
    def clears(state):
        tick()
        if not state & MULTIPLE:
            return state in UNIT  # Exactly one anywhere; zero moves are allowed.
        # Prefer moves onto odd piles, but try both parities before rejecting.
        for odd in (True, False):
            for high, cost, destinations in moves:
                if state & high:
                    for u in destinations:
                        if bool(state & u) == odd:
                            tick()
                            if clears(state - cost + u):
                                return True
        return False

    return clears


def almost_states(t):
    # Here t > N, so there is exactly one pile with more than one pebble.
    for k in range(N):
        for pile in V:
            others = (v for v in V if v != pile)
            for singles in combinations(others, k):
                tick()
                yield (t - k) * UNIT[pile] + sum(UNIT[v] for v in singles)


def all_states(left, i=0, prefix=0):
    if i == N - 1:
        yield prefix + left * UNIT[i]
    else:
        for x in range(left + 1):
            tick()
            yield from all_states(left - x, i + 1, prefix + x * UNIT[i])


def unpack(state):
    return tuple((state >> (BITS * i)) & MASK for i in V)


def scan(adj, progress):
    # Strict reading: "at most one" includes singleton-only configurations.
    # Sizes 2..N therefore fail both tests. "Least" does not imply monotonicity:
    # test every subsequent size in order and compare at the FIRST AS pass.
    clears = make_solver(adj)
    failures = []
    try:
        for t in range(N + 1, LIMIT + 1):
            tick()
            progress.update(t=t, phase="almost", count=0)
            for state in almost_states(t):
                ok = clears(state)
                progress["count"] += 1
                if not ok:
                    failures.append(unpack(state))
                    break
            else:
                progress.update(phase="all", count=0)
                for state in all_states(t):
                    tick()
                    ok = clears(state)
                    progress["count"] += 1
                    if not ok:
                        return False, {
                            "n": N,
                            "edges": [(i, j) for j in V for i in range(j)
                                      if adj[j] & (1 << i)],
                            "t": t,
                            "configuration": unpack(state),
                            "smaller_obstructions": [
                                tuple(int(v < k) for v in V)
                                for k in range(2, N + 1)
                            ] + failures,
                        }
                return True, None
        return False, None
    finally:
        clears.cache_clear()


def verify(witness):
    # Rebuild from the report alone. No packed states, search cache, graph
    # shortcuts, or search configuration generators are used here.
    def require(condition, reason):
        if not condition:
            raise ValueError(reason)

    n, t = witness["n"], witness["t"]
    require(type(n) is int and n == N and type(t) is int and 2 <= t <= LIMIT,
            "invalid witness parameters")
    neighbors = [set() for _ in range(n)]
    for a, b in witness["edges"]:
        tick()
        require(type(a) is int and type(b) is int and 0 <= a < n and
                0 <= b < n and a != b and b not in neighbors[a],
                "invalid simple edge list")
        neighbors[a].add(b)
        neighbors[b].add(a)

    color = {0: 0}
    stack = [0]
    odd = False
    while stack:
        tick()
        a = stack.pop()
        for b in neighbors[a]:
            if b not in color:
                color[b] = 1 - color[a]
                stack.append(b)
            elif color[b] == color[a]:
                odd = True
    require(len(color) == n and odd, "graph outside the conjecture domain")

    arcs = tuple((a, b) for a in range(n) for b in sorted(neighbors[a]))

    @lru_cache(maxsize=CACHE_CAP)
    def reachable(x):
        tick()
        if sum(x) == 1:
            return True
        for a, b in arcs:
            if x[a] >= 2:
                tick()
                y = list(x)
                y[a] -= 2
                y[b] += 1
                if reachable(tuple(y)):
                    return True
        return False

    def valid(x, size):
        return len(x) == n and all(type(v) is int and v >= 0 for v in x) and sum(x) == size

    try:
        bad = tuple(witness["configuration"])
        require(valid(bad, t) and not reachable(bad), "invalid refuting configuration")
        previous = witness["smaller_obstructions"]
        require(len(previous) == t - 2, "missing smaller size")
        for size, x in enumerate(previous, 2):
            tick()
            x = tuple(x)
            require(valid(x, size) and sum(v > 1 for v in x) <= 1 and not reachable(x),
                    "invalid smaller-size obstruction")

        # Independent stars-and-bars enumeration, filtering the literal definition.
        for bars in combinations(range(t + n - 1), n - 1):
            tick()
            ends = (-1,) + bars + (t + n - 1,)
            x = tuple(ends[i + 1] - ends[i] - 1 for i in range(n))
            if sum(v > 1 for v in x) <= 1:
                require(reachable(x), "an almost stacked configuration fails at t")
    finally:
        reachable.cache_clear()


def main():
    global deadline
    completed = matched = 0
    last = active = witness = None
    verifying = False
    status = "none_found"
    note = "No counterexample was found within the stated range."
    try:
        # Start beyond the reported seven-vertex range, with sparse graphs
        # first (fewer legal moves); a connected odd-cycle graph has >= N edges.
        for m in range(N, N * (N - 1) // 2 + 1):
            tick()
            for columns, adj in graph_classes(m):
                tick()
                distant = distant_if_eligible(adj)
                if distant is None:
                    continue
                active = {"key": (m, columns)}
                if distant:
                    # Put one at r and t-1 at distance d >= 4. Until first
                    # arrival at r its singleton cannot move. For the other
                    # pebbles, weight 2^(-dist(v,r)) never increases, and the
                    # initial weight is < 1 since t-1 <= 15. Arrival is thus
                    # impossible, and moves outside r cannot erase the last
                    # outside pebble. This rejects every searched t exactly.
                    equal, candidate = False, None
                else:
                    equal, candidate = scan(adj, active)
                if candidate is not None:
                    verifying = True
                    deadline = START + 882
                    verify(candidate)
                    witness = candidate
                    status = "counterexample"
                    note = "Independent verification confirmed a failing configuration at the first almost stacked passing size."
                    break
                completed += 1
                matched += int(equal)
                last = active["key"]
                active = None
            if witness is not None:
                break
    except (TimeUp, KeyboardInterrupt) as exc:
        if verifying:
            status = "error"
            note = "Independent verification was interrupted before certification, so no witness is reported."
        elif isinstance(exc, TimeUp):
            note = "The search reached its time cutoff without a verified counterexample."
        else:
            note = "The search was interrupted without a verified counterexample."
    except Exception as exc:
        status, witness = "error", None
        note = f"The computation failed with {type(exc).__name__}: {exc}."

    checked = (
        "n=8 connected non-bipartite simple graph classes in increasing "
        "(edge count, lex-greatest column tuple) order, column j encoding earlier "
        "neighbors by bit index; sizes 2..8 have singleton obstructions; "
        f"completed first {completed} classes (last key {last}), testing sizes "
        "9..16 through the first almost stacked pass and all tuples at that pass; "
        f"{matched} matched there and {completed - matched} had no pass through 16"
    )
    if active is not None:
        checked += f"; current key {active['key']}"
        if "t" in active:
            t = active["t"]
            if t > N + 1:
                checked += f", sizes 9..{t - 1} rejected"
            if active["phase"] == "almost":
                checked += (f", t={t}: decided first {active['count']} almost stacked "
                            "states by (singleton count, pile index, singleton tuple)")
            else:
                checked += (f", t={t}: all almost stacked states passed and first "
                            f"{active['count']} full tuples decided in lexicographic order")
    print(json.dumps({"status": status, "checked": checked, "witness": witness, "note": note}))


if __name__ == "__main__":
    main()
```
