```python
from time import monotonic

START = monotonic()
SEARCH_END = START + 865
VERIFY_END = START + 892

import json
from functools import lru_cache
from itertools import combinations

N = 8
LAST = 16
UNIT = tuple(1 << (5 * v) for v in range(N))
LOW = sum(UNIT)
popcount = getattr(int, "bit_count", lambda x: bin(x).count("1"))


class Deadline(Exception):
    pass


def poll(end=SEARCH_END):
    if monotonic() >= end:
        raise Deadline


def canonical(adj):
    # The code of an ordering lists, for each vertex, its mask of earlier
    # neighbors. Accept exactly the lexicographically greatest code.
    k = len(adj)
    digits = tuple(row & ((1 << v) - 1) for v, row in enumerate(adj))
    twins = tuple(
        sum(1 << w for w in range(k)
            if not ((adj[v] ^ adj[w]) & ~((1 << v) | (1 << w))))
        for v in range(k)
    )

    def beaten(i, remaining, scores):
        todo = remaining
        while todo:
            poll()
            b = todo & -todo
            v = b.bit_length() - 1
            # Swapping two unused twins fixes the entire chosen prefix.
            todo &= ~twins[v]
            if scores[v] > digits[i]:
                return True
            if scores[v] == digits[i] and remaining != b:
                nxt = tuple(s | (1 << i) if adj[v] & (1 << w) else s
                            for w, s in enumerate(scores))
                if beaten(i + 1, remaining ^ b, nxt):
                    return True
        return False

    return not beaten(0, (1 << k) - 1, (0,) * k)


def graphs():
    # A maximal code has maximal prefixes: improving a prefix improves the
    # whole code. Its prefixes are connected too: in a connected graph a
    # nonempty prefix can always take a neighbor rather than a zero mask.
    # Thus canonical connected extensions miss no connected isomorphism class.
    max_edges = N * (N - 1) // 2

    def extend(adj, edges, target):
        poll()
        k = len(adj)
        if k == N:
            yield adj
            return
        future_min = N - k - 1
        future_max = max_edges - k * (k + 1) // 2
        for mask in range(1, 1 << k):
            poll()
            count = edges + popcount(mask)
            if not count + future_min <= target <= count + future_max:
                continue
            child = tuple(row | (1 << k) if mask & (1 << v) else row
                          for v, row in enumerate(adj)) + (mask,)
            if canonical(child):
                yield from extend(child, count, target)

    # Start just beyond the reported range; fewer edges means fewer possible
    # directed moves to examine per state.
    for target in range(N - 1, max_edges + 1):
        poll()
        yield from extend((0,), 0, target)


def almost_codes(t):
    # Only called for t > N, so there is exactly one pile, not just at most one.
    for unit in UNIT:
        eligible = LOW ^ unit
        singles = 0
        while True:
            poll()
            yield (t - popcount(singles)) * unit | singles
            if singles == eligible:
                break
            singles = (singles - eligible) & eligible


def all_codes(left, v=0, prefix=0):
    poll()
    if v == N - 1:
        yield prefix | (left * UNIT[v])
        return
    for x in range(left + 1):
        poll()
        yield from all_codes(left - x, v + 1, prefix | (x * UNIT[v]))


def unpack(code):
    return tuple((code // u) & 31 for u in UNIT)


def packed_solver(adj):
    # Five bits per count suffice since total size never exceeds 16.
    near = {UNIT[v]: sum(UNIT[w] for w in range(N) if row & (1 << w))
            for v, row in enumerate(adj)}

    @lru_cache(maxsize=262144)
    def stackable(code):
        poll()
        piles = ((code >> 1) | (code >> 2) | (code >> 3) | (code >> 4)) & LOW
        occupied = (piles | code) & LOW
        if occupied and not (occupied & (occupied - 1)):
            return True

        # Occupied destinations first is only an ordering heuristic.
        for zone in (occupied, LOW ^ occupied):
            sources = piles
            while sources:
                poll()
                u = sources & -sources
                sources ^= u
                targets = near[u] & zone
                while targets:
                    poll()
                    v = targets & -targets
                    targets ^= v
                    if stackable(code - 2 * u + v):
                        return True
        return False

    return stackable


class Progress:
    def __init__(self):
        self.done = self.no_pass = 0
        self.edges = None
        self.t = N + 1
        self.na = self.nf = 0
        self.full = False

    def description(self):
        text = (
            f"n=8, labels 0..7; sizes 2..8 fail by distinct singletons. "
            f"Completed the first {self.done} connected isomorphism classes in "
            "increasing (edge count, canonical backward-neighbor-mask tuple) order. "
            "For each, tested sizes 9..16 in order, almost-stacked configurations "
            "in increasing (pile label, singleton mask) order through first failure "
            "or all-pass; tested all tuples lexicographically at the first all-pass "
            f"and stopped that graph. Of the completed graphs, {self.no_pass} had "
            "no restricted pass through 16."
        )
        if self.edges is not None:
            text += (
                f" Next graph edges={self.edges}: each size 9 <= s < {self.t} "
                f"tested through its first restricted failure; at t={self.t}, "
                f"decided the first {self.na} restricted configurations"
            )
            if self.full:
                text += f" (all passed) and the first {self.nf} unrestricted tuples"
            text += "."
        return text


def scan(adj, progress):
    solve = packed_solver(adj)
    earlier = {}
    try:
        # Read "least" literally, without assuming monotonicity in size.
        # A restricted failure also rules out an unrestricted pass at that size.
        for t in range(N + 1, LAST + 1):
            progress.t, progress.na, progress.nf, progress.full = t, 0, 0, False
            poll()
            for code in almost_codes(t):
                poll()
                ok = solve(code)
                progress.na += 1
                if not ok:
                    earlier[t] = unpack(code)
                    break
            else:
                progress.full = True
                for code in all_codes(t):
                    poll()
                    ok = solve(code)
                    progress.nf += 1
                    if not ok:
                        return ({
                            "n": N, "edges": progress.edges, "t": t,
                            "configuration": unpack(code),
                        }, earlier)
                return None
        return None
    finally:
        solve.cache_clear()


def verify(witness, earlier):
    # Independent literal tuple search, with adjacency rebuilt from the
    # reportable edge list. No packed transitions, masks, or search cache reused.
    n, t = witness["n"], witness["t"]
    if n != 8 or not 9 <= t <= 16:
        raise ValueError("candidate outside search domain")
    neighbors = [set() for _ in range(n)]
    for u, v in witness["edges"]:
        poll(VERIFY_END)
        if not (type(u) is int and type(v) is int and 0 <= u < v < n):
            raise ValueError("invalid edge")
        if v in neighbors[u]:
            raise ValueError("duplicate edge")
        neighbors[u].add(v)
        neighbors[v].add(u)
    seen, todo = {0}, [0]
    while todo:
        poll(VERIFY_END)
        for v in neighbors[todo.pop()]:
            if v not in seen:
                seen.add(v)
                todo.append(v)
    if len(seen) != n:
        raise ValueError("disconnected candidate")

    def valid(c, size):
        return (len(c) == n and all(type(x) is int and x >= 0 for x in c)
                and sum(c) == size)

    @lru_cache(maxsize=131072)
    def direct(c):
        poll(VERIFY_END)
        # Zero moves are allowed; the single final vertex is not prescribed.
        if sum(x != 0 for x in c) == 1:
            return True
        for u, x in enumerate(c):
            if x >= 2:
                for v in neighbors[u]:
                    poll(VERIFY_END)
                    d = list(c)
                    d[u] -= 2
                    d[v] += 1
                    if direct(tuple(d)):
                        return True
        return False

    try:
        c = tuple(witness["configuration"])
        if not valid(c, t) or direct(c):
            raise ValueError("unrestricted obstruction did not verify")

        for s in range(2, t):
            poll(VERIFY_END)
            d = (1,) * s + (0,) * (n - s) if s <= n else earlier[s]
            if not valid(d, s) or sum(x > 1 for x in d) > 1 or direct(d):
                raise ValueError(f"restricted obstruction failed at size {s}")

        # Independently enumerate via stars and bars, filtering by the literal
        # definition rather than trusting the pile-and-subset generator.
        end = t + n - 1
        for bars in combinations(range(end), n - 1):
            poll(VERIFY_END)
            walls = (-1,) + bars + (end,)
            d = tuple(walls[i + 1] - walls[i] - 1 for i in range(n))
            if sum(x > 1 for x in d) <= 1 and not direct(d):
                raise ValueError("first restricted pass did not verify")
    finally:
        direct.cache_clear()


def main():
    p = Progress()
    status, witness = "none_found", None
    note = "No discrepancy was found within the tested sizes; a first restricted pass above 16 remains untested."
    verifying = False
    try:
        for adj in graphs():
            poll()
            p.edges = [[u, v] for u in range(N) for v in range(u + 1, N)
                       if adj[u] & (1 << v)]
            result = scan(adj, p)
            if result is not None:
                candidate, earlier = result
                verifying = True
                verify(candidate, earlier)
                status, witness = "counterexample", candidate
                note = "Independent verification found a nonstackable tuple at the least size where every almost-stacked tuple is stackable."
                break
            p.done += 1
            p.no_pass += int(not p.full)
            p.edges = None
    except Deadline:
        if verifying:
            status = "error"
            note = "Independent verification reached its deadline, so no witness is reported."
        else:
            note = "The search reached its time budget without establishing a counterexample."
    except Exception as exc:
        status, witness = "error", None
        note = f"{type(exc).__name__} prevented completion: {exc}."
    return {"status": status, "checked": p.description(), "witness": witness, "note": note}


if __name__ == "__main__":
    print(json.dumps(main(), separators=(",", ":")))
```
