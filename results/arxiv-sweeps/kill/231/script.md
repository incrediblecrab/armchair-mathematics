```python
import sys
import time

START = time.monotonic()
DEADLINE = START + 855  # Reserve time for independent verification and output.
sys.dont_write_bytecode = True

import json
from itertools import combinations


class Expired(Exception):
    pass


class Candidate(Exception):
    pass


def poll():
    if time.monotonic() >= DEADLINE:
        raise Expired


count = getattr(int, "bit_count", lambda x: bin(x).count("1"))


def indices(mask):
    while mask:
        poll()
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


# Strict reading: distinct supports, not merely distinct words; exactly one
# opposite-bit position per pair. There is no linearity or length restriction.
#
# A mixed column is a complete bipartite graph on its zero and one rows.
# These graphs partition the edges of K_m. Columns using only one bit value
# affect neither pair colours nor triples. Discard them during search, then
# pad each row to weight k using its own private columns. This realizes the
# same coloured graph with distinct supports unless two already-saturated
# rows have equal supports, in which case no padding could help.
def next_columns(groups, graph, cap, u, v):
    # The unique column covering uv is forced to be next; orient it u=0,v=1.
    # With one slot left, a row must resolve ALL its remaining edges at once.
    a = graph[v] if cap[v] == 1 else 1 << u
    b = graph[u] if cap[u] == 1 else 1 << v
    if a & b:
        return
    can_a = can_b = (1 << len(graph)) - 1
    for i in indices(b):
        can_a &= graph[i]
    if a & ~can_a:
        return
    for i in indices(a):
        can_b &= graph[i]

    blocks = []
    for group in groups:
        poll()
        s = group & ~(a | b)
        if not s or not s & (can_a | can_b):
            continue
        # Identical prefix rows are interchangeable after fixing a and b.
        # Enumerate counts on each side, not permutations of those rows.
        prefix = [0]
        for i in indices(s):
            prefix.append(prefix[-1] | (1 << i))
        representative = (s & -s).bit_length() - 1
        blocks.append((s, prefix, graph[representative]))

    def split(j, left, right, allow_l, allow_r):
        poll()
        if j == len(blocks):
            yield left, right
            return
        s, prefix, neighbours = blocks[j]
        n = len(prefix) - 1
        nl = n if s & allow_l else 0
        nr = n if s & allow_r else 0
        # Within this block every pair is unresolved. Outside it all members
        # have the same neighbours, so one representative suffices below.
        for total in range(min(n, nl + nr), -1, -1):
            poll()
            for lsize in range(max(0, total - nr), min(nl, total) + 1):
                poll()
                rsize = total - lsize
                yield from split(
                    j + 1,
                    left | prefix[lsize],
                    right | (prefix[total] ^ prefix[lsize]),
                    allow_l & neighbours if rsize else allow_l,
                    allow_r & neighbours if lsize else allow_r,
                )

    yield from split(0, a, b, can_a, can_b)


def certified_free_set(cols, goal):
    # Rainbow-free subsets from opposite sides of one column can be united:
    # every crossing triple repeats that column's colour. Use at most two
    # levels of this construction as a sufficient, not necessary, certificate.
    if not cols or goal > 8:
        return False
    roots = cols[-1:] if goal == 4 else cols
    for a, b in roots:
        poll()
        if min(4, count(a)) + min(4, count(b)) < goal:
            continue
        x, y = min(2, count(a)), min(2, count(b))
        if x + y >= goal:
            return True
        for p, q in cols:
            poll()
            x = max(x, min(2, count(a & p)) + min(2, count(a & q)))
            y = max(y, min(2, count(b & p)) + min(2, count(b & q)))
            if x + y >= goal:
                return True
    return False


def has_hitting_set(rows, budget):
    m = len(rows)
    colours = [[0] * m for _ in range(m)]
    for i, j in combinations(range(m), 2):
        poll()
        z, o = rows[i]
        p, q = rows[j]
        colour = (z & q) | (o & p)
        if count(colour) != 1:
            raise ValueError("Invalid edge partition at a search leaf")
        colours[i][j] = colour

    triples = []
    for i, j, h in combinations(range(m), 3):
        poll()
        x, y, z = colours[i][j], colours[i][h], colours[j][h]
        if x != y and x != z and y != z:
            triples.append((1 << i) | (1 << j) | (1 << h))

    def solve(alive, left):
        poll()
        used = packed = branch = 0
        for edge in triples:
            poll()
            if edge & alive == edge and not edge & used:
                used |= edge
                packed += 1
                if packed > left:
                    return False
                if not branch:
                    branch = edge
        if not branch:
            return True
        # Every hitting set must take at least one vertex of this intact edge.
        for i in indices(branch):
            if solve(alive ^ (1 << i), left - 1):
                return True
        return False

    return solve((1 << m) - 1, budget)


class Case:
    def __init__(self, k, m):
        self.k, self.m = k, m
        self.delta = (1 << k) - m
        self.goal = m - self.delta
        self.tested = self.pruned = 0
        self.started = self.done = False
        full = (1 << m) - 1
        self.walk = self.visit([(0, 0)] * m, [full ^ (1 << i) for i in range(m)], ())

    def visit(self, rows, graph, cols):
        poll()
        yield None  # Resumable DFS; only a path per active case is retained.
        cap, saturated, groups, active = [], set(), {}, []
        for i, (z, o) in enumerate(rows):
            poll()
            support = z | o
            r = self.k - count(support)
            if r < 0 or (r == 0 and (graph[i] or support in saturated)):
                return
            if r == 0:
                saturated.add(support)
            cap.append(r)
            groups[z, o] = groups.get((z, o), 0) | (1 << i)
            if graph[i]:
                active.append(i)

        if certified_free_set(cols, self.goal):
            self.pruned += 1
            return
        if not active:
            hit = has_hitting_set(rows, self.delta)
            self.tested += 1
            if not hit:
                raise Candidate(self, rows, len(cols))
            return

        if self.goal == 4:
            # Unless some future column contains a 2-by-2 (four free rows),
            # each future mixed column costs more incidences than it covers edges.
            edges = sum(count(graph[i]) for i in active) // 2
            if edges >= sum(cap[i] for i in active):
                self.pruned += 1
                return

        active.sort(key=lambda i: (cap[i], -count(graph[i]), i))
        # In a clique of unresolved pairs the suffix subcubes must be disjoint.
        # A greedy clique gives a sound integer volume bound, not a heuristic
        # rejection based on failure to construct a completion.
        available, volume = (1 << self.m) - 1, 0
        for i in active:
            poll()
            if available & (1 << i):
                volume += 1 << (self.k - cap[i])
                if volume > 1 << self.k:
                    return
                available &= graph[i]

        u = active[0]
        v = next(i for i in active if graph[u] & (1 << i))
        mark = 1 << len(cols)
        for a, b in next_columns(groups.values(), graph, cap, u, v):
            poll()
            newrows, newgraph = rows.copy(), graph.copy()
            for i in indices(a):
                z, o = rows[i]
                newrows[i] = (z | mark, o)
                newgraph[i] &= ~b
            for i in indices(b):
                z, o = rows[i]
                newrows[i] = (z, o | mark)
                newgraph[i] &= ~a
            yield from self.visit(newrows, newgraph, cols + ((a, b),))


def make_words(k, rows, width):
    slack = [k - count(z | o) for z, o in rows]
    total, offset, words = sum(slack), 0, []
    for (z, o), n in zip(rows, slack):
        poll()
        mixed = "".join("0" if z & (1 << j) else "1" if o & (1 << j) else "*"
                        for j in range(width))
        words.append(mixed + "*" * offset + "0" * n + "*" * (total - offset - n))
        offset += n
    return words


def verify(k, words):
    # Independent verifier: parse literal words, recover actual column indices,
    # then search for a rainbow-free kept set, not a hitting set by deletions.
    if type(k) is not int or k < 2 or not words:
        return False
    supports = set()
    for w in words:
        poll()
        if len(w) != len(words[0]) or set(w) - {"0", "1", "*"}:
            return False
        s = tuple(i for i, c in enumerate(w) if c != "*")
        if len(s) != k or s in supports:
            return False
        supports.add(s)

    m = len(words)
    colour = {}
    for i, j in combinations(range(m), 2):
        poll()
        opposite = -1
        for h, (a, b) in enumerate(zip(words[i], words[j])):
            poll()
            if (a == "0" and b == "1") or (a == "1" and b == "0"):
                if opposite != -1:
                    return False
                opposite = h
        if opposite == -1:
            return False
        colour[i, j] = opposite

    delta = (1 << k) - m
    if not 0 <= delta < m:
        return False
    forbidden = [[0] * m for _ in range(m)]
    for i, j, h in combinations(range(m), 3):
        poll()
        if len({colour[i, j], colour[i, h], colour[j, h]}) == 3:
            for a, b, c in ((i, j, h), (i, h, j), (j, h, i)):
                forbidden[a][b] |= 1 << c
                forbidden[b][a] |= 1 << c

    def can_keep(chosen, options, need):
        poll()
        if need == 0:
            return True
        while count(options) >= need:
            poll()
            bit = options & -options
            options ^= bit
            x = bit.bit_length() - 1
            suffix = options
            prior = chosen
            while prior:
                poll()
                y = prior & -prior
                prior ^= y
                suffix &= ~forbidden[x][y.bit_length() - 1]
            if can_keep(chosen | bit, suffix, need - 1):
                return True
        return False

    return not can_keep(0, (1 << m) - 1, m - delta)


def advance(case, until):
    case.started = True
    while not case.done:
        poll()
        if time.monotonic() >= until:
            return
        if next(case.walk, True) is True:
            case.done = True


def main():
    global DEADLINE
    # Every word fixes k bits of a Boolean cube, and pair conflicts make the
    # associated subcubes disjoint: m <= 2^k. At m <= 2^(k-1)+1 keeping any
    # two rows suffices (keep all if m < 2). The suggested 3*2^(k-2) endpoint
    # is NOT treated as a domain restriction.
    cases = [Case(k, m) for k in range(2, 6)
             for m in range((1 << (k - 1)) + 2, (1 << k) + 1)]
    status, witness = "none_found", None
    note = "No counterexample exists in the exhausted cases."
    verifying = False
    try:
        try:
            # Probe in increasing size so one difficult case cannot starve all
            # larger sizes, then resume the cheapest unfinished case first.
            for case in cases:
                poll()
                advance(case, min(DEADLINE, time.monotonic() + 3))
            for case in cases:
                poll()
                advance(case, DEADLINE)
        except Candidate as candidate:
            verifying = True
            DEADLINE = START + 892
            case, rows, width = candidate.args
            words = make_words(case.k, rows, width)
            if not verify(case.k, words):
                raise ValueError("Independent verification rejected the candidate")
            status = "counterexample"
            witness = {"k": case.k, "words": words}
            note = "Independent reconstruction found no rainbow-free complement of the required size."
    except Expired:
        if verifying:
            status = "error"
            note = "The verification deadline expired before the candidate could be certified."
        else:
            note = "The search reached its wall-time cutoff without a verified counterexample."
    except Exception as exc:
        status = "error"
        note = f"{type(exc).__name__}: {exc}."

    full = [f"({c.k},{c.m})" for c in cases if c.done]
    partial = [f"({c.k},{c.m}):{c.tested}/{c.pruned}"
               for c in cases if c.started and not c.done]
    checked = (
        "All lengths; analytically all k>=2 with m<=2^(k-1)+1; "
        "exhausted (k,m): " + (", ".join(full) or "none") +
        "; partial (k,m):N/P, meaning the first N unpruned code leaves tested "
        "and first P rainbow-free-certificate subtrees pruned in this script's "
        "deterministic per-case DFS: " + (", ".join(partial) or "none")
    )
    print(json.dumps({"status": status, "checked": checked, "witness": witness, "note": note}))


if __name__ == "__main__":
    main()
```
