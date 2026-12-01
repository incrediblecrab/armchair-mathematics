```python
import time

START = time.monotonic()
SEARCH_END = START + 735
HARD_END = START + 875

import gc
import json
from array import array
from bisect import bisect_left
from functools import lru_cache


class Budget(Exception):
    pass


deadline = SEARCH_END


def tick():
    if time.monotonic() >= deadline:
        raise Budget("wall-time limit")


def require(ok, message):
    if not ok:
        raise ValueError(message)


def mex(bits):
    return (bits ^ (bits + 1)).bit_length() - 1


# Parent arrays: vertex i+1 has parent a[i]; 0 is the common hub.
# F is the fork obtained by trimming a midpoint-rooted P5 branch.
A = {
    "P2": (0, 1),
    "P3": (0, 1, 2),
    "F": (0, 1, 1),
    "G": (0, 1, 1, 3),
    "H": (0, 1, 2, 2),
    "I": (0, 1, 2, 3, 1, 5),
    "J": (0, 1, 1, 3, 3),
    "K": (0, 1, 2, 2, 4, 5, 5, 7),
    "L": (0, 1, 2, 3, 1, 5, 6),
}

# k copies of the first branch, one of each listed defect, and q bare
# spokes. In particular (F, [], k, 0) is the P5 construction for k >= 3.
RECIPES = [
    ("F", ()), ("P2", ()), ("P3", ()),
    ("F", ("P3",)), ("G", ("H",)), ("P2", ("F", "P3")),
    ("H", ("G", "P2")), ("J", ()), ("P2", ("K",)),
    ("F", ("I",)), ("P3", ("J", "H")), ("L", ("F",)),
    ("G", ("J",)), ("I", ("P3",)), ("F", ("K", "P2")),
]


def build(names, q, extra):
    """Build the original tree, not the trimmed game board."""
    edges = []
    for p in [A[s] for s in names] + [(0,)] * q:
        tick()
        offset = len(edges)
        for parent in p:
            edges.append((offset + parent if parent else 0, len(edges) + 1))
    deg = [0] * (len(edges) + 1)
    for u, v in edges:
        tick()
        deg[u] += 1
        deg[v] += 1
    require(deg[0] >= 3, "hub is not a branch vertex")
    tips = [v for v, d in enumerate(deg) if d == 1]
    for v in tips:
        tick()
        edges.append((v, len(edges) + 1))
    if extra:
        v = len(edges) + 1
        edges.extend(((tips[0], v), (v, v + 1)))
    return edges


def audit(edges):
    """Check treehood and trace the threads after the specified splitting."""
    n = len(edges) + 1
    adj = [[] for _ in range(n)]
    for u, v in edges:
        tick()
        require(0 <= u < n and 0 <= v < n and u != v, "invalid edge")
        adj[u].append(v)
        adj[v].append(u)
    seen = {0}
    stack = [0]
    while stack:
        tick()
        for v in adj[stack.pop()]:
            if v not in seen:
                seen.add(v)
                stack.append(v)
    require(len(seen) == n, "not a tree")  # connected with n-1 edges
    leaves = {v for v in seen if len(adj[v]) == 1}
    split = {adj[v][0] for v in leaves} - leaves
    piece = {}
    m = 0
    for i, (u, v) in enumerate(edges):
        tick()
        if u in leaves or v in leaves:
            continue
        x = n + 2 * i if u in split else u
        y = n + 2 * i + 1 if v in split else v
        piece.setdefault(x, []).append(y)
        piece.setdefault(y, []).append(x)
        m += 1
    traced = 0
    for x, neighbors in piece.items():
        tick()
        if len(neighbors) == 2:
            continue
        for y in neighbors:
            tick()
            prev, end, length = x, y, 1
            while len(piece[end]) == 2:
                tick()
                a, b = piece[end]
                prev, end = end, b if a == prev else a
                length += 1
            bound = 2 if len(neighbors) >= 3 and len(piece[end]) >= 3 else 3
            require(length <= bound, "thread bound violated")
            traced += length
    require(traced == 2 * m, "thread audit missed edges")
    return m


def compile_branches(names):
    """
    While a stem is blank, a branch exports its internal moves and its two
    possible stem moves. After a stem move the branch is independent, so
    only its Grundy value is exported. A protected tip has a permanently
    blank original leaf edge and imposes no constraint.
    """
    types, intern, roots = [], {}, {}
    for name in sorted(set(names)):
        tick()
        p = A[name]
        full = (1 << len(p)) - 1
        kids = [0] * (len(p) + 1)
        for i, v in enumerate(p):
            kids[v] |= 1 << i
        bad = []
        for v in range(1, len(kids)):
            if kids[v]:
                stem = 1 << (v - 1)
                bad.extend(((stem, kids[v]), (kids[v], stem)))

        @lru_cache(None)
        def local(pos, neg):
            tick()
            closed = (pos | neg) & 1
            internal = set()
            release = [-1, -1]
            bits = 0
            blank = full ^ (pos | neg)
            while blank:
                tick()
                e = blank & -blank
                blank -= e
                for d, (x, y) in enumerate(((pos | e, neg), (pos, neg | e))):
                    if any((x & a) == a and (y & b) == b for a, b in bad):
                        continue
                    child = local(x, y)
                    if closed:
                        bits |= 1 << child
                    elif e == 1:
                        release[d] = child
                    else:
                        internal.add(child)
            if closed:
                return mex(bits)
            sig = (tuple(sorted(internal)), *release)
            if sig not in intern:
                for t in internal:
                    bits |= 1 << types[t][3]
                for g in release:
                    if g >= 0:
                        bits |= 1 << g
                intern[sig] = len(types)
                types.append((*sig, mex(bits)))  # last field: unconstrained hub
            return intern[sig]

        try:
            roots[name] = local(0, 0)
        finally:
            local.cache_clear()
    return types, tuple(sorted(roots[s] for s in names))


def configurations(types, initial):
    """Index all residual multisets of non-bare branches in dependency order."""
    rows, index = [], {}
    entries = 0

    def visit(c):
        nonlocal entries
        tick()
        if c in index:
            return index[c]
        moves, cuts = set(), []
        free = 0
        for i, t in enumerate(c):
            tick()
            inner, plus, minus, independent = types[t]
            free ^= independent
            if i and c[i - 1] == t:
                continue
            rest = c[:i] + c[i + 1:]
            j = visit(rest)
            cuts.append((j, plus, minus))
            for u in inner:
                tick()
                at = bisect_left(rest, u)
                moves.add(visit(rest[:at] + (u,) + rest[at:]))
        entries += len(moves) + len(cuts)
        if len(rows) >= 50000 or entries > 450000:
            raise Budget("configuration limit")
        i = len(rows)
        rows.append((len(c), free, tuple(moves), tuple(cuts)))
        index[c] = i
        return i

    root = visit(initial)
    return rows, root


def layer(rows, q, previous):
    """
    Table for exactly q blank bare spokes. h=0,1,2 means no hub arrow,
    only outgoing, or only incoming. Once both signs occur the arms are
    independent. A last stem move must leave both signs at the hub.
    """
    values = array("H")
    for i, (k, free, inner, cuts) in enumerate(rows):
        tick()
        for h in range(3):
            bits = 0
            for j in inner:
                tick()
                bits |= 1 << values[3 * j + h]
            if q:
                for d in (1, 2):
                    if (h | d) == 3:
                        bits |= 1 << (free ^ ((q - 1) & 1))
                    elif k + q > 1:
                        bits |= 1 << previous[3 * i + d]
            for j, plus, minus in cuts:
                tick()
                for d, g in ((1, plus), (2, minus)):
                    if g < 0:
                        continue
                    if (h | d) == 3:
                        other = rows[j][1] ^ (q & 1)
                    elif k + q > 1:
                        other = values[3 * j + d]
                    else:
                        continue
                    bits |= 1 << (g ^ other)
            values.append(mex(bits))
    return values


def independent_value(edges):
    """
    Separate verifier on the actual original edges, including leaf edges.
    A rooted node is (directions already seen, sorted unmarked children).
    Marking an edge splits the tree. Reject that orientation iff a newly
    exhausted endpoint does not have both signs; XOR the two components.
    No branch interface, periodicity or trimming is used here.
    """
    adj = [[] for _ in range(len(edges) + 1)]
    for u, v in edges:
        tick()
        adj[u].append(v)
        adj[v].append(u)

    def rooted(v, parent):
        tick()
        return (0, tuple(sorted(rooted(w, v) for w in adj[v] if w != parent)))

    def successors(node, top):
        mask, kids = node
        for i, child in enumerate(kids):
            tick()
            if i and child == kids[i - 1]:
                continue
            cm, grandchildren = child
            rest = kids[:i] + kids[i + 1:]
            for d in (1, 2):
                left, right = mask | d, cm | (3 - d)
                if top and not rest and left != 3:
                    continue
                if not grandchildren and right != 3:
                    continue
                yield (left, rest), (right, grandchildren)
            for changed, detached in successors(child, False):
                tick()
                at = bisect_left(rest, changed)
                yield (mask, rest[:at] + (changed,) + rest[at:]), detached

    memo = {}

    def sg(node):
        tick()
        if node in memo:
            return memo[node]
        if len(memo) >= 300000:
            raise Budget("independent verifier memory limit")
        mask, kids = node
        if mask == 3 and len(kids) > 1:
            g = 0
            for child in kids:
                tick()
                g ^= sg((3, (child,)))
        else:
            bits = 0
            for left, right in successors(node, True):
                tick()
                bits |= 1 << (sg(left) ^ sg(right))
            g = mex(bits)
        memo[node] = g
        return g

    try:
        return sg(rooted(0, -1))
    finally:
        memo.clear()


coverage = []


def job(rep, fixed, k):
    names = (rep,) * k + fixed
    lo = max(0, 3 - len(names))
    base = sum(len(A[s]) for s in names)
    first = build(names, lo, False)
    require(audit(first) == base + lo, "wrong base edge count")
    require(audit(build(names, lo, True)) == base + lo + 1, "wrong lift")
    # Above lo the hub stays branching; increasing q only adds length-1
    # leaf threads. The extra path always adds a separate one-edge piece.
    types, initial = compile_branches(names)
    rows, root = configurations(types, initial)
    previous = None
    periods = {}
    record = [rep, list(fixed), k, lo, None]
    for q in range(193):
        tick()
        values = layer(rows, q, previous)
        previous = values
        if q < lo:
            continue
        m, g = base + q, values[3 * root]
        if q == lo and m <= 10:
            require(independent_value(first) == g, "small-member game mismatch")
        # A move on the additional non-leaf edge can always be made in
        # either direction: both ends retain an unmarked original leaf edge.
        failures = [b for b in (0, 1)
                    if ((g ^ b) == 0) != ((m + b) % 2 == 0)]
        if q == lo:
            coverage.append(record)
        record[4] = q
        if failures:
            b = failures[0]
            return build(names, q, b), m + b, g ^ b
        if q >= max(2, lo):
            # For q+1 >= 2 the layer transition depends ONLY on the entire
            # preceding layer and parity. Full byte equality proves repetition;
            # matching just the initial-position nimbers would not suffice.
            key = (q & 1, values.tobytes())
            if key in periods:
                record[4] = "infinity"
                break
            periods[key] = q
    return None


def main():
    global deadline
    active = list(RECIPES)
    candidate = None
    status, witness = "none_found", None
    note = "No counterexample occurred in the reported ranges."
    verifying = False
    try:
        for k in range(1, 33):
            if time.monotonic() >= SEARCH_END or not active:
                break
            keep = []
            for rep, fixed in active:
                now = time.monotonic()
                if now >= SEARCH_END:
                    break
                deadline = min(SEARCH_END, now + 12)
                try:
                    candidate = job(rep, fixed, k)
                    keep.append((rep, fixed))
                except Budget:
                    # Only completed parameter values have coverage records.
                    pass
                if candidate is not None:
                    break
                gc.collect()
            if candidate is not None:
                break
            active = keep

        if candidate is not None:
            verifying = True
            deadline = HARD_END
            edges, m, predicted = candidate
            require(audit(edges) == m, "witness edge-count mismatch")
            actual = independent_value(edges)
            require(actual == predicted, "independent Grundy values disagree")
            require((actual == 0) != (m % 2 == 0), "witness does not refute")
            witness = {"vertices": len(edges) + 1, "edges": edges,
                       "m": m, "grundy": actual}
            status = "counterexample"
            winner = "second" if actual == 0 else "first"
            note = f"The independently verified winner is the {winner} player with m={m}."
    except (Budget, ValueError, RecursionError, MemoryError) as exc:
        status, witness = "error", None
        where = "Witness verification" if verifying else "Search"
        note = f"{where} failed: {type(exc).__name__}: {exc}."

    checked = (
        "Records [R,D,k,lo,hi] cover every integer lo<=q<=hi, including "
        "unbounded hi marked infinity: at hub 0 attach k branches R, one "
        "branch per entry of D, and q one-edge spokes; branch arrays give "
        "the parent of each successive local vertex starting at 1. Attach "
        "a new original leaf to each resulting tip. Test both this tree "
        "and its lift adding a two-edge path at the first such tip. Arrays="
        + json.dumps(A, separators=(",", ":")) + "; records="
        + json.dumps(coverage, separators=(",", ":"))
    )
    print(json.dumps({"status": status, "checked": checked,
                      "witness": witness, "note": note}, separators=(",", ":")))


if __name__ == "__main__":
    main()
```
