```python
import time

START = time.monotonic()

import base64
import itertools
import json
import zlib
from collections import OrderedDict, deque
from functools import lru_cache

deadline = START + 830  # Reserve time for independent certificate verification.
PROOF_CAP = 512 * 1024
pop = getattr(int, "bit_count", lambda x: bin(x).count("1"))


class OutOfTime(Exception):
    pass


def tick():
    if time.monotonic() >= deadline:
        raise OutOfTime


def require(condition, message):
    if not condition:
        raise ValueError(message)


def bits(mask):
    while mask:
        tick()
        b = mask & -mask
        yield b
        mask -= b


def graph(edges):
    return tuple(sorted((min(a, b), max(a, b)) for a, b in edges))


def incidence(n, edges):
    inc = [[] for _ in range(n)]
    for i, (a, b) in enumerate(edges):
        inc[a].append(i)
        inc[b].append(i)
    return inc


def connected_bridgeless(edges, inc):
    # Skip a parent EDGE, not a parent vertex.
    seen = [-1] * len(inc)
    clock = 0

    def visit(v, parent):
        nonlocal clock
        tick()
        low = seen[v] = clock
        clock += 1
        for e in inc[v]:
            if e == parent:
                continue
            a, b = edges[e]
            w = a ^ b ^ v
            if seen[w] < 0:
                t = visit(w, e)
                if t is None or t > seen[v]:
                    return None
                low = min(low, t)
            else:
                low = min(low, seen[w])
        return low

    return visit(0, -1) is not None and clock == len(inc)


def petersen(expand):
    pairs = list(itertools.combinations(range(1, 6), 2))
    if expand:
        pairs.remove((1, 2))
    masks = [sum(1 << x for x in p) for p in pairs]
    edges = [(i, j) for j in range(len(pairs)) for i in range(j)
             if not (masks[i] & masks[j])]
    if expand:
        ports = [i for i, p in enumerate(pairs) if p[0] >= 3]
        edges.extend((v, 9 + k) for k, v in enumerate(ports))
        edges.extend(((9, 10), (9, 11), (10, 11)))
    return graph(edges)


# Each local table has constant size, independent of the input order.
# Labels in a table row are converted to singleton domains.
def table(stars):
    rows = tuple(tuple(1 << i for i in p)
                 for s in stars for p in itertools.permutations(s))
    full = 0
    for row in rows:
        for x in row:
            full |= x

    @lru_cache(maxsize=8192)
    def project(a, b, c):
        x = y = z = 0
        for i, j, k in rows:  # At most 72 rows.
            if i & a and j & b and k & c:
                x |= i
                y |= j
                z |= k
        return x, y, z

    return full, project


THREE = table([(0, 1, 2)])
# A four-cover labels each edge by the nonempty subset of matchings using
# it. At a cubic vertex the subset sizes MUST be 2,1,1, partitioning 1111.
FOUR = table([(15 ^ a ^ b, a, b)
              for a, b in itertools.combinations((1, 2, 4, 8), 2)])
TARGET = table(incidence(12, petersen(True)))


def solve(edges, inc, relation, fixed=(), proof=None):
    full, project = relation
    initial = [full] * len(edges)
    for e, label in fixed:
        initial[e] = 1 << label

    def record(token):
        if proof is not None and len(proof) <= PROOF_CAP:
            proof.append(token)

    def visit(dom, pending):
        tick()
        while pending:
            tick()
            v = pending.pop()
            i, j, k = inc[v]
            allowed = project(dom[i], dom[j], dom[k])
            if not allowed[0]:
                record(0)
                return None
            for e, mask in zip(inc[v], allowed):
                if mask != dom[e]:
                    dom[e] = mask
                    a, b = edges[e]
                    pending.append(v ^ a ^ b)

        best = -1
        size = 100
        for e, mask in enumerate(dom):
            s = pop(mask)
            if 1 < s < size:
                best, size = e, s
                if s == 2:
                    break
        if best < 0:
            return dom
        record(best + 1)
        for value in bits(dom[best]):
            child = dom.copy()
            child[best] = value
            result = visit(child, list(edges[best]))
            if result is not None:
                return result
        return None

    return visit(initial, list(range(len(inc))))


def three_colorable(edges, inc):
    # Any solution can rename its three colors to satisfy this root triple.
    return solve(edges, inc, THREE, zip(inc[0], range(3))) is not None


def cover(edges, inc):
    # Up to renaming the four matchings, only the position of the double
    # label matters at vertex zero. A shorter cover can be padded by repeats.
    for j in range(3):
        tick()
        fixed = [(inc[0][(j + k) % 3], x) for k, x in enumerate((3, 4, 8))]
        sol = solve(edges, inc, FOUR, fixed)
        if sol is not None:
            labels = [x.bit_length() - 1 for x in sol]
            result = []
            for color in (1, 2, 4, 8):
                m = [e for e, label in enumerate(labels) if color & label]
                if m not in result:
                    result.append(m)
            return result
    return None


def iso_key(n, edges):
    # Individualize/refine depth first; never store the set of labelings.
    adj = [[] for _ in range(n)]
    for a, b in edges:
        adj[a].append(b)
        adj[b].append(a)

    def search(part):
        tick()
        while True:
            tick()
            ids = [0] * n
            for j, cell in enumerate(part):
                for v in cell:
                    ids[v] = j
            new = []
            for cell in part:
                groups = {}
                for v in cell:
                    sig = tuple(sorted(ids[u] for u in adj[v]))
                    groups.setdefault(sig, []).append(v)
                new.extend(groups[s] for s in sorted(groups))
            if len(new) == len(part):
                break
            part = new
        if len(part) == n:
            return bytes(u for cell in part
                         for u in sorted(ids[w] for w in adj[cell[0]]))
        j = min((i for i, c in enumerate(part) if len(c) > 1),
                key=lambda i: len(part[i]))
        c = part[j]
        best = None
        for v in c:
            tick()
            key = search(part[:j] + [[v], [w for w in c if w != v]]
                         + part[j + 1:])
            if best is None or key < best:
                best = key
        return best

    return search([list(range(n))])


@lru_cache(maxsize=1024)
def ring_ok(rows):
    # Keep one orientation signature of the graph induced on the spokes'
    # outer ends. Ties are allowed; this is only an isomorphism pruning rule.
    g = len(rows)

    def signature(start, step):
        out = []
        for j in range(g):
            i = (start + step * j) % g
            out.append(sum(1 << k for k in range(1, g)
                           if rows[i] & (1 << ((i + step * k) % g))))
        return tuple(out)

    s = signature(0, 1)
    for i in range(g):
        tick()
        if signature(i, 1) > s or signature(i, -1) > s:
            return False
    return True


def cores(n):
    # Generate all connected simple cubic graphs of girth >= 5, up to
    # possible repetitions. Root at a shortest cycle. Its spokes have
    # distinct ends off the cycle: a chord or shared end makes a shorter cycle.
    for g in range(5, n // 2 + 1):
        tick()
        r = g // 2
        moore = (1 + 3 * ((1 << r) - 1) if g % 2
                 else 2 * ((1 << r) - 1))
        if moore > n:
            break
        adj = [0] * n

        def flip(a, b):
            adj[a] ^= 1 << b
            adj[b] ^= 1 << a

        for i in range(g):
            flip(i, (i + 1) % g)
            flip(i, g + i)

        def fill(i, used, lower):
            tick()
            if i == used:
                if used == n:
                    yield tuple((a, b) for a in range(n)
                                for b in range(a + 1, n) if adj[a] >> b & 1)
                return
            if pop(adj[i]) == 3:
                if i == 2 * g - 1:
                    mask = (1 << g) - 1
                    if not ring_ok(tuple((a >> g) & mask for a in adj[g:2*g])):
                        return
                yield from fill(i + 1, used, i + 2)
                return
            reached = front = 1 << i
            for _ in range(g - 2):
                new = 0
                for bit in bits(front):
                    new |= adj[bit.bit_length() - 1]
                front = new & ~reached
                reached |= front
                if not front:
                    break
            # As-yet unseen vertices can be named in order of discovery.
            for j in range(lower, min(n, used + 1)):
                tick()
                if reached >> j & 1 or pop(adj[j]) == 3:
                    continue
                flip(i, j)
                yield from fill(i, max(used, j + 1), j + 1)
                flip(i, j)

        yield from fill(g, 2 * g, g + 1)


def proposals(n):
    # A double edge contracts to one edge; the outside ends are distinct
    # by bridgelessness (apart from the order-two base). A simple triangle
    # contracts to one vertex. Both reductions preserve 3-edge-colorability
    # in both directions, and preserve connectedness and bridgelessness.
    for h in hard(n - 2):
        inc = incidence(n - 2, h)
        x, y = n - 2, n - 1
        for e, (a, b) in enumerate(h):
            tick()
            yield graph(h[:e] + h[e+1:] + ((a, x), (x, y), (x, y), (y, b))), True
        for v, ids in enumerate(inc):
            tick()
            out = [ab for e, ab in enumerate(h) if e not in ids]
            for u, e in zip((v, x, y), ids):
                a, b = h[e]
                out.append((u, a ^ b ^ v))
            out.extend(((v, x), (x, y), (y, v)))
            yield graph(out), True

    # For a shortest cycle of length four, remove it and pair its ports
    # in one of the two ways pairing adjacent ports. Neither makes a loop
    # (there was no triangle). At least one pairing is bridgeless:
    # if the outside is connected, only an outside bridge separating the
    # ports 2:2 can survive pairing. All such bridges give the same split
    # (bridge-tree splits are compatible). If disconnected, there are two
    # components with two ports each; pair across them. Every internal
    # bridge then lies on a cycle, since it used to separate the two ports.
    # A 3-coloring after either reduction extends over the square: give
    # both links between the pairs a color different from both pair colors.
    for h in hard(n - 4):
        p, q, r, s = range(n - 4, n)
        square = ((p, q), (q, r), (r, s), (s, p))
        for i, (a, b) in enumerate(h):
            for j in range(i + 1, len(h)):
                tick()
                c, d = h[j]
                base = h[:i] + h[i+1:j] + h[j+1:] + square
                for u, v in ((c, d), (d, c)):
                    yield graph(base + ((a, p), (b, q), (u, r), (v, s))), False

    for edges in cores(n):
        yield edges, False


def hard(n):
    # By the reductions above and the Moore bound, the only missing base
    # is the triple edge at order two, which is 3-edge-colorable. Every
    # 3-edge-colorable graph maps to a single target star.
    if n < 10:
        return
    seen = OrderedDict()
    for edges, known_non_three in proposals(n):
        tick()
        inc = incidence(n, edges)
        if not known_non_three and three_colorable(edges, inc):
            continue
        if not connected_bridgeless(edges, inc):
            continue
        key = iso_key(n, edges)
        if key in seen:
            continue
        if len(seen) == 1024:
            seen.popitem(last=False)  # Eviction can only cause a repeat.
        seen[key] = None
        yield edges


def selected():
    # Cheap extra probes beyond the suggested exhaustive range: Petersen
    # dot products at 18, then the flower snarks J_5, J_7 and J_9.
    h = petersen(False)
    a, b = h[0]
    kept = [v for v in range(10) if v not in (a, b)]
    port = []
    right = []
    for u, v in h[1:]:
        if u in kept and v in kept:
            right.append((10 + kept.index(u), 10 + kept.index(v)))
        else:
            port.append(10 + kept.index(u if u in kept else v))
    for j, (c, d) in enumerate(h[1:], 1):
        if a in (c, d) or b in (c, d):
            continue
        for perm in itertools.permutations(port):
            tick()
            yield 18, graph(list(h[1:j] + h[j+1:]) + right
                            + list(zip((a, b, c, d), perm)))
    for m in (5, 7, 9):
        out = []
        for i in range(m):
            tick()
            v = 4 * i
            w = 4 * ((i + 1) % m)
            out.extend(((v, v+1), (v, v+2), (v, v+3), (v+1, w+1)))
            if i + 1 == m:
                out.extend(((v+2, w+3), (v+3, w+2)))
            else:
                out.extend(((v+2, w+2), (v+3, w+3)))
        yield 4 * m, graph(out)


def verify(n, edges, matchings, proof):
    # Independent domain/hypothesis checks on the actual indexed edge list.
    inc = [[] for _ in range(n)]
    for i, (a, b) in enumerate(edges):
        tick()
        require(0 <= a < n and 0 <= b < n and a != b, "invalid input edge")
        inc[a].append(i)
        inc[b].append(i)
    require(n > 0 and all(len(row) == 3 for row in inc), "not cubic")
    for omit in range(-1, len(edges)):
        tick()
        reached = {0}
        queue = deque([0])
        while queue:
            tick()
            v = queue.popleft()
            for e in inc[v]:
                if e == omit:
                    continue
                a, b = edges[e]
                w = b if a == v else a
                if w not in reached:
                    reached.add(w)
                    queue.append(w)
        require(len(reached) == n, "disconnected or has a bridge")

    used = set()
    require(1 <= len(matchings) <= 4, "wrong cover size")
    for matching in matchings:
        degree = [0] * n
        for e in matching:
            tick()
            require(0 <= e < len(edges), "invalid matching edge")
            a, b = edges[e]
            degree[a] += 1
            degree[b] += 1
            used.add(e)
        require(all(d == 1 for d in degree), "not a perfect matching")
    require(len(used) == len(edges), "incomplete edge cover")

    # Rebuild target adjacency directly from the defining sets, independently
    # of the search table. Edge IDs are lexicographic in the endpoint IDs.
    names = [(x, y) for x in range(1, 6) for y in range(x + 1, 6)
             if (x, y) != (1, 2)]
    ports = ((3, 4), (3, 5), (4, 5))
    stars = [[] for _ in range(12)]
    eid = 0
    for u in range(12):
        for v in range(u + 1, 12):
            if v < 9:
                linked = set(names[u]).isdisjoint(names[v])
            elif u < 9:
                linked = names[u] == ports[v - 9]
            else:
                linked = True
            if linked:
                stars[u].append(eid)
                stars[v].append(eid)
                eid += 1
    require(eid == 18 and all(len(s) == 3 for s in stars), "invalid target")

    @lru_cache(maxsize=4096)
    def direct(a, b, c):
        supports = [0, 0, 0]
        for star in stars:
            tick()
            for x in star:
                if not a >> x & 1:
                    continue
                for y in star:
                    if y == x or not b >> y & 1:
                        continue
                    z = sum(star) - x - y
                    if c >> z & 1:
                        supports[0] |= 1 << x
                        supports[1] |= 1 << y
                        supports[2] |= 1 << z
        return supports

    # Replay every branch. Zero is justified ONLY by an impossible star.
    # Full sweeps, not the searcher's incremental propagation or its tables.
    pos = 0

    def replay(dom):
        nonlocal pos
        tick()
        require(pos < len(proof), "truncated refutation")
        token = proof[pos]
        pos += 1
        while True:
            tick()
            changed = False
            for i, j, k in inc:
                tick()
                x, y, z = direct(dom[i], dom[j], dom[k])
                if not x:
                    require(token == 0, "expected contradiction leaf")
                    return
                if (x, y, z) != (dom[i], dom[j], dom[k]):
                    dom[i], dom[j], dom[k] = x, y, z
                    changed = True
            if not changed:
                break
        e = token - 1
        require(0 <= e < len(edges) and pop(dom[e]) > 1, "unjustified proof node")
        for label in range(18):
            tick()
            if dom[e] >> label & 1:
                child = dom.copy()
                child[e] = 1 << label
                replay(child)

    replay([(1 << 18) - 1] * len(edges))
    require(pos == len(proof), "unused proof suffix")


def main():
    global deadline
    # Strict reading: disconnected graphs are allowed, and parallel copies
    # are separate edges. A counterexample has a counterexample component:
    # restrict its cover, and combine independent component colorings if all
    # exist. The empty graph is vacuously colorable. No target surjectivity,
    # vertex injectivity, or consistency beyond the shared edge is imposed.
    # The supplied evidence gives no numerical checked bound. Exhaust 2..14,
    # then try cheap named constructions before continuing exhaustive orders.
    last = partial = prefix = probes = 0
    checking = False
    witness = None
    status = "none_found"
    note = "No counterexample occurred in the completed search range."

    def inspect(n, edges):
        nonlocal checking
        global deadline
        inc = incidence(n, edges)
        matchings = cover(edges, inc)
        if matchings is None:
            return None
        proof = bytearray()
        if solve(edges, inc, TARGET, proof=proof) is not None:
            return None
        checking = True
        deadline = START + 890
        require(len(proof) <= PROOF_CAP, "refutation exceeded the certificate cap")
        verify(n, edges, matchings, proof)
        return {
            "vertices": n,
            "edges": edges,
            "perfect_matchings_by_zero_based_edge_id": matchings,
            "unsat_certificate": {
                "format": "Base64 of zlib-compressed preorder bytes: start all edge domains at 0..17; at each node enforce local star-bijection support to a fixed point; 0 requires contradiction, otherwise split input edge byte-1 over all surviving labels in ascending order.",
                "target_ids": "Lexicographic two-subsets except {1,2} are vertices 0..8; triangle vertices 9..11 attach to {3,4},{3,5},{4,5} respectively; index sorted endpoint pairs lexicographically from zero.",
                "data": base64.b64encode(zlib.compress(proof)).decode("ascii"),
            },
        }

    try:
        for n in range(2, 41, 2):
            tick()
            if n == 16:
                for m, edges in selected():
                    tick()
                    inc = incidence(m, edges)
                    if connected_bridgeless(edges, inc) and not three_colorable(edges, inc):
                        witness = inspect(m, edges)
                    probes += 1
                    if witness is not None:
                        break
                if witness is not None:
                    break
            partial, prefix = n, 0
            for edges in hard(n):
                tick()
                witness = inspect(n, edges)
                prefix += 1
                if witness is not None:
                    break
            if witness is not None:
                break
            last, partial, prefix = n, 0, 0
        if witness is not None:
            status = "counterexample"
            note = "Independent edge-deletion, matching-incidence and full refutation checks succeeded."
    except OutOfTime:
        if checking:
            status = "error"
            note = "Time expired before independent verification finished."
        else:
            note = "The search stopped at its wall-time cutoff without a verified counterexample."
    except Exception as exc:
        status = "error"
        note = "Search or verification failed: " + str(exc).rstrip(".") + "."

    checked = ("All connected loopless bridgeless cubic multigraphs of positive even "
               "order <= %d up to isomorphism, including cases discharged by "
               "3-edge-colorability; first %d outputs of selected() classified" % (last, probes))
    if partial:
        checked += "; first %d yields of hard(%d) classified in script order" % (prefix, partial)
    print(json.dumps({"status": status, "checked": checked, "witness": witness,
                      "note": note}, separators=(",", ":")))


if __name__ == "__main__":
    main()
```
