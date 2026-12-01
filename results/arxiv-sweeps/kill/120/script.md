```python
import time

START = time.monotonic()
DEADLINE = START + 885  # Leave time to unwind and print the result.

import json


class Deadline(Exception):
    pass


def tick():
    if time.monotonic() >= DEADLINE:
        raise Deadline


pop = getattr(int, "bit_count", lambda x: bin(x).count("1"))
TRI, DIAMOND, PENDANT, EDGE = range(4)
MAX_ORDER = 18


def vertices(mask):
    # Used only for vertex masks (at most MAX_ORDER bits) or 10-bit lane IDs.
    while mask:
        b = mask & -mask
        yield b.bit_length() - 1
        mask ^= b


def edges(g):
    return [(u, v) for u, row in enumerate(g)
            for v in vertices(row & (-1 << (u + 1)))]


def link(g, u, v):
    g[u] |= 1 << v
    g[v] |= 1 << u


def cut(g, u, v):
    g[u] &= ~(1 << v)
    g[v] &= ~(1 << u)


def add_diamond(g, t):
    # Tips t,t+1 are nonadjacent; the other two vertices are the spine.
    for u in (t, t + 1):
        link(g, u, t + 2)
        link(g, u, t + 3)
    link(g, t + 2, t + 3)


def expansions(g, step):
    n = len(g)
    es = edges(g)
    if step == 2:
        for u, row in enumerate(g):
            tick()
            _, q, r = vertices(row)
            h = list(g) + [0, 0]
            cut(h, u, q)
            cut(h, u, r)
            link(h, n, q)
            link(h, n + 1, r)
            link(h, u, n)
            link(h, u, n + 1)
            link(h, n, n + 1)
            yield TRI, (1 << u) | (3 << n), tuple(h)

        for i, (p, q) in enumerate(es):
            for j in range(i):
                tick()
                r, s = es[j]
                h = list(g) + [0, 0]
                cut(h, p, q)
                cut(h, r, s)
                link(h, p, n)
                link(h, q, n)
                link(h, r, n + 1)
                link(h, s, n + 1)
                link(h, n, n + 1)
                yield EDGE, 3 << n, tuple(h)
    else:
        for p, q in es:
            tick()
            h = list(g) + [0] * step
            cut(h, p, q)
            if step == 4:
                add_diamond(h, n)
                link(h, p, n)
                link(h, q, n + 1)
                yield DIAMOND, 15 << n, tuple(h)
            else:
                # Subdivide pq at z and attach a K4 with one subdivided edge.
                z, x, t = n, n + 1, n + 2
                link(h, p, z)
                link(h, q, z)
                link(h, z, x)
                add_diamond(h, t)
                link(h, x, t)
                link(h, x, t + 1)
                yield PENDANT, 63 << n, tuple(h)


def bridges(g):
    seen = [-1] * len(g)
    clock = 0
    result = set()

    def visit(u, parent):
        nonlocal clock
        tick()
        low = seen[u] = clock
        clock += 1
        for v in vertices(g[u]):
            if v == parent:
                continue
            if seen[v] < 0:
                t = visit(v, u)
                if t > seen[u]:
                    result.add((1 << u) | (1 << v))
                low = min(low, t)
            else:
                low = min(low, seen[v])
        return low

    visit(0, -1)
    return result


def adjacent_pair(g, pair):
    u = (pair & -pair).bit_length() - 1
    return bool(g[u] & pair)


def reduction_sites(g, want):
    # Return sites only for the highest-priority available reduction type.
    triangles, diamonds, pendants = [], [], []
    es = edges(g)
    for u, v in es:
        tick()
        common = g[u] & g[v]
        if not common:
            continue
        uv = (1 << u) | (1 << v)
        for w in vertices(common & (-1 << (v + 1))):
            tri = uv | (1 << w)
            if pop((g[u] | g[v] | g[w]) & ~tri) == 3:
                if want != TRI:
                    return ()
                triangles.append(tri)

        if want != TRI and common & (common - 1):
            # In a connected graph larger than K4 this is an induced diamond.
            i, j = vertices(common)
            d = uv | common
            a, b = g[i] & ~d, g[j] & ~d  # One external neighbor per tip.
            if a != b:
                if not (g[a.bit_length() - 1] & b):
                    diamonds.append(d)
            else:
                z = g[a.bit_length() - 1] & ~d
                if not adjacent_pair(g, g[z.bit_length() - 1] & ~a):
                    pendants.append(d | a | z)

    if want == TRI:
        return triangles
    if diamonds:
        return diamonds if want == DIAMOND else ()
    if pendants:
        return pendants if want == PENDANT else ()
    if want != EDGE:
        return ()

    blocked = bridges(g)
    sites = []
    for u, v in es:
        tick()
        uv = (1 << u) | (1 << v)
        left = g[u] & ~(1 << v)
        right = g[v] & ~(1 << u)
        if (uv not in blocked and left != right
                and not adjacent_pair(g, left) and not adjacent_pair(g, right)):
            sites.append(uv)
    return sites


def profile(g, mark):
    # Cheap isomorphism invariant before exact marked canonicalization.
    front = seen = mark
    result = []
    while front:
        tick()
        nxt = internal = 0
        for u in vertices(front):
            nxt |= g[u]
            internal += pop(g[u] & front)
        result.append((pop(front), internal))
        front = nxt & ~seen
        seen |= front
    return tuple(result)


def marked_code(g, neighbors, mark):
    # Ordered partition refinement and streamed individualization. The marked
    # vertices always occupy the first pop(mark) positions of a leaf labeling.
    n = len(g)

    def visit(part):
        while True:
            tick()
            color = [0] * n
            for i, cell in enumerate(part):
                for u in vertices(cell):
                    color[u] = i
            finer = []
            for cell in part:
                if not (cell & (cell - 1)):
                    finer.append(cell)
                    continue
                groups = {}
                for u in vertices(cell):
                    a, b, c = neighbors[u]
                    sig = tuple(sorted((color[a], color[b], color[c])))
                    groups[sig] = groups.get(sig, 0) | (1 << u)
                finer.extend(groups[k] for k in sorted(groups))
            if len(finer) == len(part):
                break
            part = finer

        if len(part) == n:
            code = 0
            for cell in part:
                a, b, c = neighbors[cell.bit_length() - 1]
                row = (1 << color[a]) | (1 << color[b]) | (1 << color[c])
                code = (code << n) | row
            return code

        i = min((j for j, c in enumerate(part) if c & (c - 1)),
                key=lambda j: pop(part[j]))
        cell = part[i]
        tried = 0
        best = None
        for u in vertices(cell):
            tick()
            bu = 1 << u
            # Such twins can be transposed while fixing every other vertex.
            if any(not ((g[u] ^ g[v]) & ~(bu | (1 << v)))
                   for v in vertices(tried)):
                continue
            tried |= bu
            code = visit(part[:i] + [bu, cell ^ bu] + part[i + 1:])
            if best is None or code < best:
                best = code
        return best

    return visit([mark, ((1 << n) - 1) ^ mark])


def accept(g, kind, mark, seen):
    sites = reduction_sites(g, kind)
    if not sites:
        return False
    if mark not in sites:
        raise ValueError("expansion did not have its inverse reduction")

    rank = profile(g, mark)
    ties = []
    for s in sites:
        tick()
        if s != mark:
            other = profile(g, s)
            if other < rank:
                return False
            if other == rank:
                ties.append(s)

    ns = [tuple(vertices(row)) for row in g]
    code = marked_code(g, ns, mark)
    key = (kind, code)
    if key in seen:
        return False
    for s in ties:
        tick()
        if marked_code(g, ns, s) < code:
            return False
    seen.add(key)
    return True


def representatives(n):
    # Completeness of the reductions for n > 4:
    # * Without triangles, any edge on a cycle admits EDGE reduction: delete
    #   it and suppress its two endpoints, preserving simplicity/connectivity.
    # * A triangle either contracts to a simple cubic vertex or shares an
    #   edge with another triangle, giving a diamond.
    # * For a diamond with distinct external neighbors a,b, replace it by ab
    #   if ab is absent; otherwise ab itself admits EDGE reduction.
    # * For coincident external neighbors x, let z be x's neighbor off the
    #   diamond. If z's other neighbors p,q are nonadjacent, undo PENDANT.
    #   Otherwise zpq contracts, or pq is the spine of a second diamond
    #   with tip z. Its external neighbor at z is x; the other is distinct
    #   from and nonadjacent to x, so this second diamond reduces.
    #
    # Minimizing (type, profile, marked_code) chooses one automorphism orbit
    # of reductions. Its inverse parent is unique up to isomorphism. For
    # each parent we stream every expansion location; attachment orientations
    # are equivalent by symmetry of the inserted gadget. The local seen set
    # removes equivalent siblings and is bounded by the number of locations:
    # at most m + binom(3m/2, 2) for a parent of order m. No order catalogue.
    tick()
    if n == 4:
        yield (14, 13, 11, 7)
        return
    for step in (2, 4, 6):
        if n - step < 4:
            continue
        for parent in representatives(n - step):
            tick()
            seen = set()
            for kind, mark, g in expansions(parent, step):
                tick()
                if accept(g, kind, mark, seen):
                    yield g


LOW = 10


def lane_tables():
    # Fixed 1024-lane bit planes, independent of graph order.
    cols, weights = [0] * LOW, [0] * (LOW + 1)
    for lane in range(1 << LOW):
        tick()
        bit = 1 << lane
        weights[pop(lane)] |= bit
        for j in vertices(lane):
            cols[j] |= bit
    return cols, weights


def optima(g, tables):
    cols, weights = tables
    n = len(g)
    r = min(n, LOW)
    full = (1 << (1 << r)) - 1
    ns = [tuple(vertices(row)) for row in g]
    gamma, c_ind = n + 1, -1
    for high in range(1 << (n - r)):
        tick()
        x = cols[:r] + [full if high & (1 << j) else 0 for j in range(n - r)]
        d = s = full
        for i, (p, q, t) in enumerate(ns):
            a, b, c = x[p], x[q], x[t]
            two_or_more = (a & b) | ((a | b) & c)
            d &= (a | b | c) & (~x[i] | two_or_more)
            s &= ~x[i] | (two_or_more & ~(a & b & c))
            if not (d or s):
                break
        h = pop(high)
        if d:
            for k in range(r + 1):
                if d & weights[k]:
                    gamma = min(gamma, h + k)
                    break
        if s:
            for k in range(r, -1, -1):
                if s & weights[k]:
                    c_ind = max(c_ind, h + k)
                    break
    if gamma > n or c_ind < 0:
        raise ValueError("missing full-set domination or empty induced set")
    return gamma, c_ind


def verify_graph(n, es, expected):
    # Independent reconstruction and scalar enumeration from the definitions.
    adj = [set() for _ in range(n)]
    for u, v in es:
        tick()
        if not (0 <= u < v < n) or v in adj[u]:
            raise ValueError("invalid witness edge")
        adj[u].add(v)
        adj[v].add(u)
    if n < 4 or any(len(row) != 3 for row in adj):
        raise ValueError("witness is not cubic")
    reached, stack = {0}, [0]
    while stack:
        tick()
        for v in adj[stack.pop()]:
            if v not in reached:
                reached.add(v)
                stack.append(v)
    if len(reached) != n:
        raise ValueError("disconnected witness")

    gamma, c_ind = n + 1, -1
    best_d = best_s = None
    for mask in range(1 << n):
        tick()
        inside = [(mask >> u) & 1 for u in range(n)]
        dom = induced = True
        for u, row in enumerate(adj):
            hits = sum(inside[v] for v in row)
            if inside[u]:
                if hits < 2:
                    dom = False
                if hits != 2:
                    induced = False
            elif hits == 0:
                dom = False
            if not dom and not induced:
                break
        size = sum(inside)
        if dom and size < gamma:
            gamma = size
            best_d = [u for u in range(n) if inside[u]]
        if induced and size > c_ind:
            c_ind = size
            best_s = [u for u in range(n) if inside[u]]
    if (gamma, c_ind) != expected or gamma <= c_ind:
        raise ValueError("independent optimum verification failed")
    return adj, {"edges": es, "gamma_1_2": gamma, "c_ind": c_ind,
                 "minimizing_D": best_d, "maximizing_S": best_s}


def isomorphic(a, b):
    # Independent of the generator's canonical codes. Extend partial
    # bijections only when all mapped edges AND nonedges are preserved.
    match = {}
    used = set()

    def extend():
        tick()
        if len(match) == len(a):
            return True
        u = max((i for i in range(len(a)) if i not in match),
                key=lambda i: sum(v in match for v in a[i]))
        for v in range(len(b)):
            tick()
            if v in used or any((p in a[u]) != (q in b[v])
                                for p, q in match.items()):
                continue
            match[u] = v
            used.add(v)
            if extend():
                return True
            used.remove(v)
            del match[u]
        return False

    return len(a) == len(b) and extend()


def main():
    status, witness = "none_found", None
    note = "No same-order pair of nonisomorphic strict violators was found."
    done = []
    current = None
    count = strict = 0
    verifying = False
    try:
        tables = lane_tables()
        # Enumeration sanity checks, not assumptions about either optimum.
        census = {4: 1, 6: 2, 8: 5, 10: 19, 12: 85, 14: 509,
                  16: 4060, 18: 41301}
        for n in range(4, MAX_ORDER + 1, 2):
            tick()
            current, count, strict = n, 0, 0
            first = None
            for g in representatives(n):
                tick()
                values = optima(g, tables)
                count += 1
                if values[0] <= values[1]:
                    continue
                strict += 1
                # Strict reading: do not guess the trilobite's identity or
                # its order. Never report a lone violator or combine orders.
                if first is None:
                    first = (edges(g), values)
                    continue
                verifying = True
                a, wa = verify_graph(n, first[0], first[1])
                b, wb = verify_graph(n, edges(g), values)
                if isomorphic(a, b):
                    raise ValueError("independent check found duplicate graphs")
                status = "counterexample"
                witness = {"order": n, "vertex_labels": "0 through order-1",
                           "graphs": [wa, wb]}
                note = ("Both nonisomorphic graphs strictly violate the inequality, "
                        "so at least one is not the exception of this order.")
                break
            if witness is not None:
                break
            if count != census[n]:
                raise ValueError("order {} census mismatch: got {}".format(n, count))
            done.append("n={}: all {} ({} strict)".format(n, count, strict))
            current = None
    except Deadline:
        if verifying:
            note = "Time expired during independent verification, so no refutation is reported."
        else:
            note = "No refutation was certified before the time cutoff."
    except Exception as exc:
        status, witness = "error", None
        note = "Search failed ({}: {}).".format(type(exc).__name__, exc)

    if current is not None:
        done.append("n={}: first {} ({} strict)".format(current, count, strict))
    checked = ("Connected simple cubic representatives with both optima computed, "
               "in this script's deterministic generation order: "
               + ("; ".join(done) if done else "none"))
    print(json.dumps({"status": status, "checked": checked,
                      "witness": witness, "note": note}, separators=(",", ":")))


if __name__ == "__main__":
    main()
```
