```python
#!/usr/bin/env python3
import time

START = time.monotonic()
SEARCH_END = START + 830
VERIFY_END = START + 880
local_end = VERIFY_END

import json
import sys
from collections import deque
from functools import lru_cache
from itertools import combinations, permutations


# No edge list for [19], or exhaustive checked interval, was supplied. To test
# that particular graph first, pass one literal JSON argument:
# '{"n":112,"edges":[[0,1],...]}' (zero-based vertices, one entry per edge).
# Do not identify a generated graph with [19] merely because of its order.
# The built-in search starts at 114, the cheapest possible order above 112.
#
# Strict reading: disconnected graphs are allowed, parallel edge occurrences
# are distinct, and the condition on f is local. Adjacent vertices may use the
# SAME Petersen star. Neither a vertex homomorphism nor surjectivity is required.


class Wall(Exception):
    pass


class Slice(Exception):
    pass


def tick():
    now = time.monotonic()
    if now >= VERIFY_END:
        raise Wall
    if now >= local_end:
        raise Slice


def paced(items):
    for item in items:
        tick()
        yield item


def require(ok, message):
    if not ok:
        raise ValueError(message)


# Primary representation: Petersen vertices and edges are lexicographically
# indexed, and an edge of the input has a 15-bit domain.
PV = list(combinations(range(1, 6), 2))
PE = [(a, b) for a, b in combinations(range(10), 2)
      if set(PV[a]).isdisjoint(PV[b])]
STARS = [tuple(i for i, e in enumerate(PE) if v in e) for v in range(10)]
ROOT = STARS[0]
ROWS = [t for star in STARS for t in permutations(star)]
MASK = [[0] * 15 for _ in range(3)]
for r, triple in enumerate(ROWS):
    for p, color in enumerate(triple):
        MASK[p][color] |= 1 << r

ALL = (1 << 15) - 1
BITS = getattr(int, "bit_count", lambda x: bin(x).count("1"))
TRACE_CAP = 65536


@lru_cache(maxsize=4096)
def supported_rows(slot, domain):
    result = 0
    while domain:  # At most 15 iterations.
        bit = domain & -domain
        result |= MASK[slot][bit.bit_length() - 1]
        domain ^= bit
    return result


@lru_cache(maxsize=8192)
def narrow(a, b, c):
    live = supported_rows(0, a) & supported_rows(1, b) & supported_rows(2, c)
    if not live:
        return (0, 0, 0)
    return tuple(sum(1 << i for i in range(15) if row[i] & live)
                 for row in MASK)


def admissible(n, edges):
    if 2 * len(edges) != 3 * n:
        return None
    inc = [[] for _ in paced(range(n))]
    for i, (a, b) in paced(enumerate(edges)):
        require(0 <= a < n and 0 <= b < n, "Endpoint outside the vertex set")
        if a == b:
            return None
        inc[a].append(i)
        inc[b].append(i)
    if any(len(s) != 3 for s in paced(inc)):
        return None

    # Low links use parent EDGE identities, not parent vertices.
    seen = [-1] * n
    low = [0] * n
    clock = 0

    def dfs(v, parent_edge):
        nonlocal clock
        tick()
        seen[v] = low[v] = clock
        clock += 1
        for e in inc[v]:
            if e == parent_edge:
                continue
            a, b = edges[e]
            w = b if v == a else a
            if seen[w] < 0:
                if not dfs(w, e) or low[w] > seen[v]:
                    return False
                low[v] = min(low[v], low[w])
            else:
                low[v] = min(low[v], seen[w])
        return True

    for v in paced(range(n)):
        if seen[v] < 0 and not dfs(v, -1):
            return None
    return inc


def solve(edges, inc, three_only, trace):
    # S5 is transitive on ORDERED Petersen stars: send the center pair
    # to {1,2}, then permute its three complementary elements. Thus vertex
    # zero can be pinned in incidence order. The proof checker tests the orbit.
    initial = [sum(1 << c for c in ROOT) if three_only else ALL] * len(edges)
    for e, c in zip(inc[0], ROOT):
        initial[e] = 1 << c

    def emit(token):
        if trace is not None:
            if len(trace) >= TRACE_CAP:
                raise Slice
            trace.append(token)

    def visit(d, seeds):
        tick()
        q = deque(seeds)
        queued = set(q)
        while q:
            tick()
            v = q.popleft()
            queued.remove(v)
            s = inc[v]
            reduced = narrow(d[s[0]], d[s[1]], d[s[2]])
            if not reduced[0]:
                emit(-1)
                return None
            for e, new in zip(s, reduced):
                if new != d[e]:
                    d[e] = new
                    a, b = edges[e]
                    w = b if a == v else a
                    if w not in queued:
                        queued.add(w)
                        q.append(w)

        pivot, best = -1, 16
        for i, mask in paced(enumerate(d)):
            size = BITS(mask)
            if 1 < size < best:
                pivot, best = i, size
                if size == 2:
                    break
        if pivot < 0:
            return [x.bit_length() - 1 for x in paced(d)]

        emit(pivot)
        choices = d[pivot]
        while choices:
            tick()
            bit = choices & -choices
            choices ^= bit
            child = d.copy()
            child[pivot] = bit
            found = visit(child, edges[pivot])
            if found is not None:
                return found
        return None

    return visit(initial, range(len(inc)))


def check_positive(inc, coloring):
    for s in paced(inc):
        a, b, c = (coloring[e] for e in s)
        require(all(0 <= x < 15 for x in (a, b, c)) and len({a, b, c}) == 3,
                "Invalid positive certificate")
        require(any(v in PE[b] and v in PE[c] for v in PE[a]),
                "Positive certificate does not give a star")


def replay(n, edges, proof):
    # Independent verifier. No low links, primary Petersen tables, bit-domain
    # propagation, branching heuristic, or search routine are used here.
    inc = [[] for _ in paced(range(n))]
    for i, (a, b) in paced(enumerate(edges)):
        require(type(a) is int and type(b) is int and 0 <= a < n
                and 0 <= b < n and a != b, "Invalid witness edge")
        inc[a].append(i)
        inc[b].append(i)
    require(all(len(s) == 3 for s in paced(inc)), "Noncubic witness")

    # Deletion is harmless iff the deleted edge's endpoints remain connected.
    for banned, (src, dst) in paced(enumerate(edges)):
        reached, todo = {src}, [src]
        while todo and dst not in reached:
            tick()
            v = todo.pop()
            for e in inc[v]:
                if e != banned:
                    a, b = edges[e]
                    w = a if b == v else b
                    if w not in reached:
                        reached.add(w)
                        todo.append(w)
        require(dst in reached, "Witness contains a bridge")

    pairs = [(1 << i) | (1 << j) for i in range(5) for j in range(i + 1, 5)]
    target = [(a, b) for a, b in combinations(pairs, 2) if (a & b) == 0]
    colors = range(len(target))
    legal = [(i, j, k) for i, j, k in paced(permutations(colors, 3))
             if any(v in target[j] and v in target[k] for v in target[i])]
    root = [i for i in colors if pairs[0] in target[i]]
    index = {frozenset(e): i for i, e in enumerate(target)}
    orbit = set()
    for perm in paced(permutations(range(5))):
        def image(x):
            return sum(1 << perm[j] for j in range(5) if x & (1 << j))
        orbit.add(tuple(index[frozenset(image(v) for v in target[c])]
                        for c in root))
    require(orbit == set(legal), "Root normalization failed")

    domains = [frozenset(colors)] * len(edges)
    for e, c in zip(inc[0], root):
        domains[e] = {c}
    pos = 0

    # Proof format: preorder, -1 = local contradiction, otherwise split on
    # that input edge, with one child per surviving color in increasing order.
    # Surviving colors are computed to a fixed point before interpreting a split.
    def node(d, dirty):
        nonlocal pos
        tick()
        require(pos < len(proof), "Truncated UNSAT proof")
        token = proof[pos]
        pos += 1
        dirty = set(dirty)
        while dirty:
            tick()
            e, f, g = inc[dirty.pop()]
            x, y, z = set(), set(), set()
            for i, j, k in legal:  # Exactly 60 constant-size rows.
                if i in d[e] and j in d[f] and k in d[g]:
                    x.add(i)
                    y.add(j)
                    z.add(k)
            if not x:
                require(token == -1, "Expected a contradiction leaf")
                return
            for h, allowed in ((e, x), (f, y), (g, z)):
                if d[h] != allowed:
                    d[h] = allowed
                    dirty.update(edges[h])

        require(0 <= token < len(edges) and len(d[token]) > 1,
                "Unjustified UNSAT proof node")
        for c in sorted(d[token]):
            tick()
            child = d.copy()
            child[token] = {c}
            node(child, edges[token])

    node(domains, range(n))
    require(pos == len(proof), "Trailing UNSAT proof nodes")


# Deterministic labelled samples, not an isomorphism-free enumeration.
# The integer sampler chooses cases only; no random test decides colorability.
def sampler(seed):
    state = seed + 1

    def draw(m):
        nonlocal state
        state = (6364136223846793005 * state + 1442695040888963407) % (1 << 64)
        return (state >> 32) % m

    return draw


def shuffle(a, draw):
    for i in paced(range(len(a) - 1, 0, -1)):
        j = draw(i + 1)
        a[i], a[j] = a[j], a[i]


def two_cycles(n, draw):
    h = n // 2
    p = list(range(h))
    shuffle(p, draw)
    edges = []
    for i in paced(range(h)):
        j = (i + 1) % h
        edges.extend(((i, j), (h + i, h + j), (i, h + p[i])))
    return edges


def flower(n):
    m = n // 4
    edges = []
    for i in paced(range(m)):
        a, b = 4 * i, 4 * ((i + 1) % m)
        twist = int(i == m - 1)
        edges.extend(((a, a + 1), (a, a + 2), (a, a + 3),
                      (a + 1, b + 1), (a + 2, b + 2 + twist),
                      (a + 3, b + 3 - twist)))
    return edges


def dot_chain(n, draw):
    if n % 8 == 2:
        m, edges = 10, PE.copy()
    elif n % 8 == 4:
        m, edges = 20, flower(20)
    else:
        m = 8 + n % 8
        edges = two_cycles(m, draw)

    # Replace two independent edges with a Petersen four-terminal fragment.
    u, v = PE[0]
    rem = [x for x in range(10) if x not in (u, v)]
    block = [(rem.index(a), rem.index(b)) for a, b in PE if a in rem and b in rem]
    ports = [[rem.index(x) for x in rem if (min(w, x), max(w, x)) in PE]
             for w in (u, v)]
    while m < n:
        tick()
        i = draw(len(edges))
        a, b = edges[i]
        options = [j for j, e in paced(enumerate(edges)) if a not in e and b not in e]
        j = options[draw(len(options))]
        c, d = edges[j]
        edges = [e for h, e in paced(enumerate(edges)) if h not in (i, j)]
        edges.extend((m + x, m + y) for x, y in block)
        for ends, port in zip(((a, b), (c, d)), ports):
            flip = draw(2)
            edges.extend(((ends[0], m + port[flip]), (ends[1], m + port[1 - flip])))
        m += 8
    return edges


def generate(n, ident):
    draw = sampler(ident)
    k = ident % 16
    if k == 0:
        p = list(range(n))
        shuffle(p, draw)
        return ([(i, (i + 1) % n) for i in paced(range(n))]
                + [(p[i], p[i + 1]) for i in paced(range(0, n, 2))])
    if k <= 5:
        return two_cycles(n, draw)
    if k == 10 and n % 8 == 4:
        return flower(n)
    if k <= 10:
        # Configuration pairing can produce parallel edges, loops, bridges,
        # or several components; only the actual hypotheses are filtered.
        stubs = [i // 3 for i in paced(range(3 * n))]
        shuffle(stubs, draw)
        return [(stubs[i], stubs[i + 1]) for i in paced(range(0, 3 * n, 2))]
    return dot_chain(n, draw)


def read_argument():
    require(len(sys.argv) <= 2, "Expected at most one literal JSON argument")
    if len(sys.argv) == 1:
        return None
    require(len(sys.argv[1]) <= 65536, "Graph argument too large")
    obj = json.loads(sys.argv[1])
    require(type(obj) is dict and type(obj.get("n")) is int and obj["n"] == 112
            and type(obj.get("edges")) is list, "Expected a 112-vertex edge list")
    result = []
    for e in paced(obj["edges"]):
        require(type(e) is list and len(e) == 2
                and all(type(x) is int and 0 <= x < 112 for x in e),
                "Malformed edge in argument")
        result.append(tuple(e))
    return result


def classify(n, edges, ident):
    global local_end
    inc = admissible(n, edges)
    if inc is None:
        return "outside", None

    if ident >= 0 and ident % 16 == 0:
        # Even cycle plus a perfect matching: supply and check an actual map.
        f = [ROOT[i % 2] for i in paced(range(n))] + [ROOT[2]] * (n // 2)
    else:
        try:
            local_end = min(SEARCH_END, time.monotonic() + (2 if ident < 0 else 0.2))
            try:
                f = solve(edges, inc, True, None)
            except Slice:
                f = None
            if f is None:
                # Failure of the one-star shortcut is NEVER a refutation.
                local_end = min(SEARCH_END, time.monotonic() + (100 if ident < 0 else 2))
                proof = []
                try:
                    f = solve(edges, inc, False, proof)
                except Slice:
                    return "unresolved", None
        finally:
            local_end = VERIFY_END

        if f is None:
            replay(n, edges, proof)
            return "UNSAT", {
                "n": n, "edges": edges,
                "proof_format": "ordered-root star GAC preorder (see replay)",
                "proof": proof,
            }

    check_positive(inc, f)
    return "SAT", None


def main():
    groups = {k: [] for k in ("SAT", "UNSAT", "outside", "unresolved")}
    active = None
    status, witness = "none_found", None
    note = "No counterexample was verified in this bounded search."
    try:
        arg = read_argument()
        count = 16 * (1 + (254 - 114) // 2)
        for ident in range(-1 if arg is not None else 0, count):
            if time.monotonic() >= SEARCH_END:
                break
            active = "arg" if ident < 0 else str(ident)
            n = 112 if ident < 0 else 114 + 2 * (ident // 16)
            edges = arg if ident < 0 else generate(n, ident)
            outcome, candidate = classify(n, edges, ident)
            groups[outcome].append(active)
            active = None
            if outcome == "UNSAT":
                status, witness = "counterexample", candidate
                note = "Independent edge-deletion checks and exhaustive proof replay verified the refutation."
                break
    except Wall:
        note = "The wall-time reserve was reached without a verified counterexample."
    except (ValueError, RecursionError) as exc:
        status, witness = "error", None
        note = "Search error: " + str(exc).rstrip(".") + "."
    if active is not None:
        groups["unresolved"].append(active)

    checked = ("Labelled cases only: arg=optional supplied order-112 graph; "
               "integer id gives n=114+2*(id//16), k=id%16, edges=generate(n,id); "
               "SAT and UNSAT are completed in-domain decisions; "
               + "; ".join(k + "=[" + ",".join(ids) + "]" for k, ids in groups.items()))
    print(json.dumps({"status": status, "checked": checked, "witness": witness,
                      "note": note}, separators=(",", ":"), allow_nan=False))


if __name__ == "__main__":
    main()
```
