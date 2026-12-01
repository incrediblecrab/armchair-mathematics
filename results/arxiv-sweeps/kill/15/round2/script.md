```python
import time

START = time.monotonic()
DEADLINE = START + 750

import json
import random
from array import array


class Deadline(Exception):
    pass


def tick():
    if time.monotonic() >= DEADLINE:
        raise Deadline


def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


# The graph consists of an m-vertex core and two types of private cliques.
# Type j has t_j >= 2m+1 disjoint bidirected cliques of order k_j. There
# are no arcs between cliques. Each type has its own entry and exit ports.
#
# A path has at most m+1 clique segments: consecutive segments must be
# separated by a core vertex. With uniform clique orders, a maximizing
# path can use a fresh clique for each segment and exhaust that clique.
#
# For ANY partition, let a_j be the (m+1)-st largest red count among
# type-j cliques. At least m+1 cliques have >= a_j red vertices, and
# at least m+1 have >= k_j-a_j blue vertices. Thus every path achievable
# after making the split uniformly (a_j,k_j-a_j) was achievable in its
# own color before the change. Conversely a uniform split is realizable.
# This removes both unbounded multiplicities WITHOUT imposing symmetry
# as an extra hypothesis on the partition.


def profile(core, ports, sizes):
    """For every allowed core subset, lambda with the given uniform sizes."""
    m = len(core)
    incoming = [[] for _ in core]
    for u, row in enumerate(core):
        for v in bits(row):
            incoming[v].append(u)
    entries = []
    for j, (entry, leave) in enumerate(ports):
        entries.append(list(bits(entry)))
        for v in bits(leave):
            incoming[v].append(m + j)

    ends = []
    values = array("H")
    for mask in range(1 << m):
        tick()
        row = [0] * (m + 2)
        for v in bits(mask):
            prev = ends[mask ^ (1 << v)]
            row[v] = 1 + max((prev[u] for u in incoming[v]), default=0)
        for j, size in enumerate(sizes):
            if size:
                row[m + j] = size + max((row[u] for u in entries[j]), default=0)
        ends.append(row)
        values.append(max(row))
    return values


def build(index):
    """Even indices are seeds; odd indices saturate the same seed on core arcs."""
    seed = index // 2
    rng = random.Random(261136316 + seed)
    kind = seed % 3
    if kind == 0:
        # Example 4.7, zero-based, with feedback 7->1 and 6->2.
        # The latter makes the digons at vertex 2 intersect.
        m = 8
        arcs = [(0, 2), (0, 4), (1, 4), (1, 6), (2, 5), (2, 6),
                (2, 7), (3, 6), (4, 6), (4, 7), (5, 2), (4, 0),
                (6, 3), (7, 1), (6, 2)]
    elif kind == 1:
        # Coalesce F_2 and F_3 at their common vertex 0.
        m = 10
        arcs = []
        for b, d, middle in [(1, 4, (2, 3)), (5, 9, (6, 7, 8))]:
            arcs.extend([(0, b), (b, d), (d, 0)])
            for c in middle:
                arcs.extend([(b, c), (c, d)])
    else:
        # Orient five cyclic Fano lines as triangles and triple point 0.
        m = 9
        point = [(0, 7, 8)] + [(v,) for v in range(1, 7)]
        arcs = []
        for z in rng.sample(range(7), 5):
            tri = [z, (z + 1) % 7, (z + 3) % 7]
            if rng.randrange(2):
                tri.reverse()
            for u, v in zip(tri, tri[1:] + tri[:1]):
                arcs.extend((x, y) for x in point[u] for y in point[v])

    core = [0] * m
    for u, v in arcs:
        core[u] |= 1 << v

    def port():
        return sum(1 << u for u in rng.sample(range(m), rng.randint(1, 4)))

    ports = [(port(), port()), (port(), port())]
    if index % 2:
        # Saturation at k_1=k_2=1, allowing opposite arcs. Rejected arcs
        # stay forbidden by monotonicity. Other clique orders are subsequently
        # evaluated afresh; their lambda need not be preserved by saturation.
        target = profile(core, ports, (1, 1))[-1]
        missing = [(u, v) for u in range(m) for v in range(m)
                   if u != v and not (core[u] >> v) & 1]
        rng.shuffle(missing)
        for u, v in missing:
            tick()
            core[u] |= 1 << v
            if profile(core, ports, (1, 1))[-1] > target:
                core[u] ^= 1 << v
    return core, ports


def verify(core, ports, k, l, q, claimed, small_profile):
    """Independent literal-path enumeration on the smallest multiplicities/orders."""
    m = len(core)
    cm = (1 << m) - 1
    copies = 2 * m + 1
    n = m + 2 * copies
    graph = list(core) + [0] * (n - m)
    groups = []
    for j, (entry, leave) in enumerate(ports):
        group = ((1 << copies) - 1) << (m + j * copies)
        groups.append(group)
        for u in bits(entry):
            graph[u] |= group
        for v in bits(group):
            graph[v] = leave
    if any(row >> n or (row >> v) & 1 for v, row in enumerate(graph)):
        raise ValueError("invalid explicit digraph")

    # Enumerate paths of distinct actual vertices, with no weighted recurrence.
    # Among unused singleton copies of a type it suffices to try the first:
    # interchanging any two of them fixes the whole path prefix pointwise.
    radix = m + 2
    signatures = [0] * (cm + 1)
    direct = [0] * (cm + 1)
    visited = set()

    def representatives(choices):
        ans = choices & cm
        for group in groups:
            fresh = choices & group
            ans |= fresh & -fresh
        return ans

    def walk(v, used):
        tick()
        key = used * n + v
        if key in visited:
            return
        visited.add(key)
        s = used & cm
        c = s.bit_count()
        i = (used & groups[0]).bit_count()
        j = (used & groups[1]).bit_count()
        code = (c * radix + i) * radix + j
        signatures[s] |= 1 << code
        direct[s] = max(direct[s], used.bit_count())
        for w in bits(representatives(graph[v] & ~used)):
            walk(w, used | (1 << w))

    for v in bits(representatives((1 << n) - 1)):
        walk(v, 1 << v)
    visited.clear()
    for v in range(m):
        bit = 1 << v
        for s in range(cm + 1):
            tick()
            if s & bit:
                signatures[s] |= signatures[s ^ bit]
                direct[s] = max(direct[s], direct[s ^ bit])
    if direct != list(small_profile):
        raise ArithmeticError("smallest-member path counts disagree")

    # A singleton-copy trace expands to c+i*x+j*y vertices in fresh cliques.
    # Conversely compress each segment of a large path to a fresh singleton.
    # This gives an upper bound even if the large path revisits a clique.
    records = []
    for code in bits(signatures[cm]):
        tick()
        h, j = divmod(code, radix)
        c, i = divmod(h, radix)
        records.append((1 << code, c, i, j))

    def forbidden(x, y, budget):
        result = 0
        for bit, c, i, j in records:
            tick()
            if (x or not i) and (y or not j) and c + i*x + j*y > budget:
                result |= bit
        return result

    if (not 2 <= q <= claimed - 2 or forbidden(k, l, claimed)
            or not forbidden(k, l, claimed - 1)):
        raise ArithmeticError("witness domain or longest path disagrees")
    for x in range(k + 1):
        for y in range(l + 1):
            tick()
            red = forbidden(x, y, q)
            blue = forbidden(k - x, l - y, claimed - q)
            for s in range(cm + 1):
                tick()
                if not (red & signatures[s] or blue & signatures[cm ^ s]):
                    raise ArithmeticError("independent verifier found a partition")


def split_exists(table, k, l, q, r, full):
    # Try not splitting a clique first, but include every integer split.
    for x in [0, k, *range(1, k)]:
        for y in [0, l, *range(1, l)]:
            tick()
            red = table(x, y)
            blue = table(k - x, l - y)
            for s in range(full + 1):
                if s % 64 == 0:
                    tick()
                if red[s] <= q and blue[full ^ s] <= r:
                    return True
    return False


def search_template(index, progress):
    global DEADLINE
    core, ports = build(index)
    m = len(core)
    full = (1 << m) - 1
    cache = {}

    def table(x, y):
        key = (x, y)
        if key not in cache:
            cache[key] = profile(core, ports, key)
        return cache[key]

    ell = table(0, 0)[full]
    bound = 2 * ell - 2
    progress.update(bound=bound, pairs=0, through=1)

    # Put the core in blue and min(q,k_j) vertices of each clique in red.
    # Red paths have at most q vertices. A blue path that visits a clique
    # can insert q unused red vertices there, so has at most lambda-q
    # vertices. A core-only blue path has at most ell vertices.
    # Thus r=lambda-q >= ell is settled exactly, as is q >= ell by exchange.
    # In particular max(k,l) >= 2*ell-1 settles EVERY q, for arbitrary sizes.
    for k in range(1, bound + 1):
        tick()
        for l in range(1, bound + 1):
            tick()
            length = table(k, l)[full]
            if length >= 2 * ell - 1:
                # Lambda is nondecreasing in both orders.
                if l == 1:
                    progress["pairs"] = bound * bound
                    return None
                progress["pairs"] = k * bound
                break
            for q in range(2, length // 2 + 1):
                tick()
                r = length - q
                if r < ell and not split_exists(table, k, l, q, r, full):
                    progress["candidate"] = (index, k, l, q)
                    DEADLINE = START + 880
                    verify(core, ports, k, l, q, length, table(1, 1))
                    return {
                        "template": index, "q": q, "lambda": length,
                        "core_vertices": list(range(m)),
                        "core_arcs": [[u, v] for u in range(m) for v in bits(core[u])],
                        "clique_types": [
                            {"copies": 2*m + 1, "order": size,
                             "core_to_clique": list(bits(entry)),
                             "clique_to_core": list(bits(leave))}
                            for size, (entry, leave) in zip((k, l), ports)
                        ],
                        "construction": "Add the specified disjoint bidirected cliques; "
                                        "each listed port incidence joins every vertex "
                                        "of its clique in the indicated direction; no other arcs."
                    }
                progress["through"] = q
            progress.update(pairs=(k - 1)*bound + l, through=1)
    return None


def coverage(p):
    text = (f"Fully completed build(i) templates: 0 <= i < {p['done']}; "
            "both clique orders arbitrary positive integers, both multiplicities "
            "arbitrary integers >= 2m+1 (m = core order), every admissible q.")
    if p["bound"] is not None:
        b = p["bound"]
        text += (f" For i={p['done']}: all orders with max(k,l)>{b}, plus the first "
                 f"{p['pairs']} pairs in lexicographic [1,{b}]^2, all admissible q "
                 "and the same multiplicities.")
        if p["through"] >= 2:
            text += (f" For the next order pair, min(q,lambda-q) from 2 through "
                     f"{p['through']} also passed.")
    if "candidate" in p:
        text += " Candidate tested at (i,k,l,q)=" + str(p["candidate"]) + "."
    return text


def main():
    p = {"done": 0, "bound": None}
    status, witness = "none_found", None
    note = "No counterexample was found in the stated families."
    try:
        for i in range(1024):
            tick()
            witness = search_template(i, p)
            if witness is not None:
                status = "counterexample"
                note = "Independent path enumeration confirmed the refutation."
                break
            p.update(done=i + 1, bound=None)
    except Deadline:
        if "candidate" in p:
            status = "error"
            note = "The independent verification did not finish before its deadline."
        else:
            note = "The time limit stopped the search after the reported coverage."
    except Exception as exc:
        status, witness = "error", None
        note = f"The search stopped with {type(exc).__name__}: {exc}."
    print(json.dumps({"status": status, "checked": coverage(p),
                      "witness": witness, "note": note}, separators=(",", ":")))


if __name__ == "__main__":
    main()
```
