```python
import time

START = time.monotonic()
VERIFY_BY = START + 880
import json
from random import Random


class PhaseEnd(Exception):
    pass


def poll(deadline):
    if time.monotonic() >= deadline:
        raise PhaseEnd


def require(condition, message):
    if not condition:
        raise ValueError(message)


# Rows are numbered bottom to top, initially with wire w in row w.
# Move (i,k) reverses rows i through i+k-1. In its own unit-width slab,
# join the old rows linearly to the new rows; outside all slabs extend
# horizontally to infinity. Exactly the k participating wires cross, at
# the slab center. Increasing blocks create only previously uncrossed pairs.
#
# Strict reading: use the affine faces, not a projective identification of
# the ends. Count triangular faces, not arbitrary three-cycles. There is
# no optimality hypothesis, and equality, even with triples, is not a hit.


def canonical_words(n, deadline):
    moves = [(i, k) for i in range(n - 1) for k in (2, 3) if i + k <= n]
    independent = [
        sum(1 << b for b, (j, h) in enumerate(moves)
            if i + k <= j or j + h <= i)
        for i, k in moves
    ]
    rows = list(range(n))
    word = []

    # Disjoint moves commute without changing any wire's crossing order.
    # After passing over an enabled smaller move, put it to sleep until
    # an overlapping move occurs. This retains the lexicographically first
    # word of each commutation class: a still-sleeping move could have
    # commuted left to the earlier position where it was passed over.
    def visit(remaining, asleep):
        poll(deadline)
        if remaining == 0:
            yield tuple(word)
            return
        for b, move in enumerate(moves):
            poll(deadline)
            i, k = move
            bit = 1 << b
            if asleep & bit or rows[i] >= rows[i + 1]:
                continue
            if k == 3 and rows[i + 1] >= rows[i + 2]:
                continue
            j = i + k - 1
            rows[i], rows[j] = rows[j], rows[i]
            word.append(move)
            yield from visit(remaining - (1 if k == 2 else 3),
                             asleep & independent[b])
            word.pop()
            rows[i], rows[j] = rows[j], rows[i]
            asleep |= bit

    yield from visit(n * (n - 1) // 2, 0)


def sample(n, j, deadline):
    rng = Random((n << 64) + j)

    def pick(size):
        return rng.getrandbits(64) % size

    rows = list(range(n))
    total = n * (n - 1) // 2
    target = pick(total - 2)
    mode = j % 4
    crossed = triples_used = 0
    word = []
    while crossed < total:
        poll(deadline)
        pairs, triples = [], []
        for i in range(n - 1):
            if rows[i] < rows[i + 1]:
                pairs.append(i)
                if i + 2 < n and rows[i + 1] < rows[i + 2]:
                    triples.append(i)
        require(pairs, "nonterminal permutation has no increasing pair")
        take_three = False
        if triples:
            if mode == 0:
                take_three = triples_used == 0 and crossed >= target
            elif mode == 1:
                take_three = pick(n) == 0
            elif mode == 2:
                take_three = pick(len(pairs) + len(triples)) < len(triples)
            else:
                take_three = pick(4) != 0
        choices, k = (triples, 3) if take_three else (pairs, 2)
        i = choices[pick(len(choices))]
        h = i + k - 1
        rows[i], rows[h] = rows[h], rows[i]
        word.append((i, k))
        crossed += 3 if take_three else 1
        triples_used += take_three
    return tuple(word)


def sampled_words(n, deadline):
    j = 0
    while True:
        poll(deadline)
        yield sample(n, j, deadline)
        j += 1


def sweep_score(n, word, deadline):
    # A face stays at one level (number of wires below it). At a block
    # reversal each interior gap dies and is reborn; the two exterior
    # gaps each acquire one boundary vertex. A bounded triangle therefore
    # has a birth, exactly one exterior touch, and a death.
    birth = [-1] * (n + 1)
    touch = [-1] * (n + 1)  # -1: none; -2: multiple; otherwise vertex ID
    seen_edges = set()
    t3 = a3 = d = 0
    for v, (i, k) in enumerate(word):
        poll(deadline)
        t3 += k == 3
        for g in range(i + 1, i + k):
            b, c = birth[g], touch[g]
            if b >= 0 and c >= 0:
                a3 += 1
                # Two vertices cannot share two wires: that wire pair
                # would cross twice. Endpoint IDs thus identify the edge.
                for edge in ((b, c), (c, v), (b, v)):
                    if edge in seen_edges:
                        d += 1
                    else:
                        seen_edges.add(edge)
            birth[g], touch[g] = v, -1
        for g in (i, i + k):
            touch[g] = v if touch[g] == -1 else -2
    return t3, a3, d


def direct(n, word, deadline):
    # Independently rebuild all crossings and edges, clip the wiring to a
    # rectangle, and walk faces using the cyclic orders of incident rays.
    require(type(n) is int and n >= 2 and n % 2 == 0, "invalid search size")
    m = len(word)
    rows = list(range(n))
    paths = [[m + 2 * w] for w in rows]
    blocks, pairs = [], set()
    for v, (i, k) in enumerate(word):
        poll(deadline)
        require(type(i) is int and type(k) is int and
                k in (2, 3) and 0 <= i <= n - k, "invalid crossing block")
        block = rows[i:i + k]
        require(block == sorted(block), "block is not increasing")
        for p, w in enumerate(block):
            paths[w].append(v)
            for z in block[:p]:
                pair = (min(w, z), max(w, z))
                require(pair not in pairs, "a wire pair crosses twice")
                pairs.add(pair)
        blocks.append(block)
        rows[i:i + k] = reversed(block)
    require(len(pairs) == n * (n - 1) // 2 and rows == list(reversed(range(n))),
            "not every pair crosses exactly once")

    ring = [[] for _ in range(m + 2 * n)]
    before, after, uses = {}, {}, {}
    for w, path in enumerate(paths):
        poll(deadline)
        path.append(m + 2 * w + 1)
        ring[path[0]] = [path[1]]
        ring[path[-1]] = [path[-2]]
        for j in range(1, len(path) - 1):
            poll(deadline)
            u, v, z = path[j - 1], path[j], path[j + 1]
            before[v, w], after[v, w] = u, z
            if u < m:
                require((u, v) not in uses, "two wires share a bounded edge")
                uses[u, v] = 0

    t3 = 0
    for v, block in enumerate(blocks):
        poll(deadline)
        # Counterclockwise: right-going rays bottom to top, then
        # left-going rays top to bottom. The outgoing order is reversed.
        ring[v] = ([after[v, w] for w in reversed(block)] +
                   [before[v, w] for w in reversed(block)])
        t3 += len(ring[v]) == 6

    # Counterclockwise frame, suppressing its four degree-two corners.
    frame = ([m + 2 * w + 1 for w in rows] +
             [m + 2 * w for w in reversed(range(n))])
    for j, v in enumerate(frame):
        poll(deadline)
        ring[v] = [frame[(j + 1) % len(frame)], ring[v][0], frame[j - 1]]

    successor = {}
    for v, around in enumerate(ring):
        poll(deadline)
        for j, u in enumerate(around):
            successor[u, v] = (v, around[j - 1])

    visited = set()
    a3 = 0
    for start in successor:
        poll(deadline)
        if start in visited:
            continue
        face, dart = [], start
        while dart not in visited:
            poll(deadline)
            visited.add(dart)
            face.append(dart[0])
            dart = successor[dart]
        require(dart == start, "face walk did not close at its start")
        # Exactly the faces not touching the frame were bounded before
        # clipping: all wires have horizontal tails outside the slabs.
        if len(face) == 3 and max(face) < m and len(set(face)) == 3:
            a3 += 1
            for j, v in enumerate(face):
                u = face[j - 1]
                uses[min(u, v), max(u, v)] += 1

    d = u = 0
    for incidence in uses.values():
        poll(deadline)
        require(0 <= incidence <= 2, "invalid triangle incidence")
        d += incidence == 2
        u += incidence == 0
    require(n * (n - 2) - 3 * a3 - u == 3 * t3 - d,
            "the two incidence counts disagree")
    return t3, a3, d, u


def description(records):
    parts = []
    for r in records:
        n, count = r["n"], r["count"]
        if r["dfs"]:
            extent = "all" if r["full"] else "first"
            parts.append(f"n={n}: {extent} {count} complete canonical words "
                         "in lexicographic (start,length) order modulo disjoint swaps")
        else:
            parts.append(f"n={n}: sample({n},j) for 0 <= j < {count}")
    return "; ".join(parts) or "No completed words"


def main():
    records = []
    # Cumulative wall-clock cutoffs reserve time for larger n even if the
    # n=8 enumeration is incomplete. n=14 exceeds the listed optimum sizes.
    schedule = ((2, 3), (4, 8), (6, 55), (8, 425),
                (10, 575), (12, 715), (14, 855))
    try:
        for n, seconds in schedule:
            end = START + seconds
            dfs = n <= 8
            r = {"n": n, "count": 0, "dfs": dfs, "full": False}
            records.append(r)
            words = canonical_words(n, end) if dfs else sampled_words(n, end)
            try:
                for word in words:
                    poll(end)
                    t3, a3, d = sweep_score(n, word, end)
                    hit = d > 3 * t3
                    if hit or r["count"] < 8 or r["count"] % 8192 == 0:
                        try:
                            vt, va, vd, vu = direct(n, word, VERIFY_BY)
                        except PhaseEnd as exc:
                            raise RuntimeError("direct verification timed out") from exc
                        require((vt, va, vd) == (t3, a3, d),
                                "independent face counts disagree")
                    r["count"] += 1
                    if hit:
                        require(vd > 3 * vt and n * (n - 2) - 3 * va < vu,
                                "direct verification did not refute the inequality")
                        return {"status": "counterexample",
                                "checked": description(records),
                                "witness": {"n": n, "word": word, "t3": vt,
                                            "a3": va, "d": vd, "u": vu,
                                            "encoding": "zero-based (bottom row, block length), initially wire w in row w"},
                                "note": "The independently traced bounded faces violate both equivalent inequalities."}
                r["full"] = True
            except PhaseEnd:
                continue
        return {"status": "none_found", "checked": description(records),
                "witness": None,
                "note": "No checked word violated the inequality; the finite search is not a proof."}
    except Exception as exc:
        return {"status": "error", "checked": description(records),
                "witness": None,
                "note": f"Search stopped with {type(exc).__name__}: {exc}."}


if __name__ == "__main__":
    print(json.dumps(main(), separators=(",", ":")))
```
