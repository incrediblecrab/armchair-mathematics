```python
import time

START = time.monotonic()
DEADLINE = START + 870

import base64
import json
import zlib


class OutOfTime(Exception):
    pass


class ProofLimit(Exception):
    pass


def tick():
    if time.monotonic() >= DEADLINE:
        raise OutOfTime


def require(condition, message):
    if not condition:
        raise ValueError(message)


popcount = getattr(int, "bit_count", lambda x: bin(x).count("1"))
PROOF_CAP = 4 * 1024 * 1024  # Bytes, not nodes.


# Strict reading: parallel edge occurrences have independent permutations,
# disconnected covers are allowed, and the two minima are taken separately.
# We search the suggested finite subdomain, not all odd fold numbers.
#
# For this subdomain it suffices to decide Delta-colorability. Give parallel
# edges distinct shifts modulo 3: the resulting translation cover is simple.
# Vizing's theorem and degree preservation then give
# Delta <= a_3 <= s_3 <= Delta+1, even if the lift is disconnected.


def spanning_tree(n, edges):
    parent = list(range(n))

    def root(v):
        while parent[v] != v:
            tick()
            v = parent[v]
        return v

    tree = set()
    for e, (u, v) in enumerate(edges):
        tick()
        a, b = root(u), root(v)
        if a != b:
            parent[a] = b
            tree.add(e)
    return tree


def graphs(n, m):
    # Degree-sort first. Among right-hand columns with identical degree and
    # identical earlier entries, put the larger current entry first. Every
    # isomorphism class survives: its lex-max degree-sorted matrix does.
    # This filter need not give a unique labeling.
    def degrees(prefix, left, top):
        tick()
        slots = n - len(prefix)
        if not slots:
            if left == 0:
                yield prefix
            return
        lo = max(1, (left + slots - 1) // slots)
        hi = min(top, left - slots + 1)
        for x in range(hi, lo - 1, -1):
            tick()
            yield from degrees(prefix + (x,), left - x, x)

    for d in degrees((), 2 * m, min(m, 3 * (n - 1))):
        tick()
        rem = list(d)
        a = [[0] * n for _ in range(n)]

        def row(i, tags):
            tick()
            if i == n - 1:
                if rem[i] == 0:
                    edges = [(u, v) for u in range(n) for v in range(u + 1, n)
                             for _ in range(a[u][v])]
                    tree = spanning_tree(n, edges)
                    if len(tree) == n - 1:
                        yield d, edges, tree
                return

            def column(j, need):
                tick()
                if j == n:
                    if need == 0:
                        yield from row(i + 1, tuple(4 * tags[v] + a[i][v]
                                                    for v in range(n)))
                    return
                hi = min(3, need, rem[j])
                if j > i + 1 and tags[j] == tags[j - 1]:
                    hi = min(hi, a[i][j - 1])
                lo = max(0, need - 3 * (n - j - 1))
                for x in range(hi, lo - 1, -1):
                    tick()
                    a[i][j] = x
                    rem[j] -= x
                    yield from column(j + 1, need - x)
                    rem[j] += x

            yield from column(i + 1, rem[i])

        yield from row(0, d)


def odd_obstruction(n, edges, k):
    for mask in range(1, 1 << n):
        tick()
        q = popcount(mask)
        if q >= 3 and q % 2:
            inside = sum(((mask >> u) & (mask >> v) & 1) for u, v in edges)
            # On the 3q lifted vertices each color contributes at most
            # (3q-1)/2 edges, while exactly 3*inside edges must be colored.
            if 6 * inside > k * (3 * q - 1):
                return True
    return False


def solve(edges, degrees, tree, L, translations, proof=None):
    # Exact SAT specialized to positive clauses and binary exclusions.
    # A true row (e,i,j,c) means tail sheet i is matched to head sheet j
    # by an edge of color c. Each required group is a positive clause;
    # every group is at-most-one. Conflicting shifts add binary exclusions.
    #
    # Relabeling sheets recursively from a tree root makes tree maps identity.
    # For translation maps the required relabelings are themselves translations.
    n, m, k = len(degrees), len(edges), max(degrees)
    anchor = degrees.index(k)
    ranks = {e: c for c, e in enumerate(
        e for e, ends in enumerate(edges) if anchor in ends)}
    offset = 2 * m * L
    groups = [0] * (offset + n * L * k)
    primary = (1 << offset) - 1
    for v in range(n):
        tick()
        if degrees[v] == k:
            # At a degree-k vertex every color must be used at every sheet.
            primary |= ((1 << (L * k)) - 1) << (offset + v * L * k)

    rows, memberships = [], []
    edge_rows = [0] * m
    shift_rows = [[0] * L for _ in edges]
    for e, (u, v) in enumerate(edges):
        tick()
        for i in range(L):
            for j in range(L):
                if e in tree and i != j:
                    continue
                for c in range(k):
                    tick()
                    # A single GLOBAL color permutation gives these pins.
                    if ((u == anchor and i == 0) or (v == anchor and j == 0)):
                        if c != ranks[e]:
                            continue
                    gs = ((2 * e) * L + i, (2 * e + 1) * L + j,
                          offset + (u * L + i) * k + c,
                          offset + (v * L + j) * k + c)
                    bit = 1 << len(rows)
                    rows.append((e, i, j, c))
                    memberships.append(gs)
                    for g in gs:
                        groups[g] |= bit
                    edge_rows[e] |= bit
                    shift_rows[e][(j - i) % L] |= bit

    keep_rows, keep_groups = [], []
    for (e, i, j, _), gs in zip(rows, memberships):
        tick()
        ban = hit = 0
        for g in gs:
            ban |= groups[g]
            hit |= 1 << g
        if translations:
            ban |= edge_rows[e] & ~shift_rows[e][(j - i) % L]
        keep_rows.append(~ban)
        keep_groups.append(~hit)

    path = []

    def search(required, live):
        tick()
        if not required:
            return [rows[q] for q in path]
        todo, best = required, len(rows) + 1
        while todo:
            tick()
            b = todo & -todo
            todo -= b
            g = b.bit_length() - 1
            choices = groups[g] & live
            count = popcount(choices)
            if count < best:
                best, split, options = count, g, choices
                if count <= 1:
                    break
        if proof is not None:
            if len(proof) + 2 > PROOF_CAP:
                raise ProofLimit
            proof.extend((split & 255, split >> 8))
        while options:
            tick()
            b = options & -options
            options -= b
            q = b.bit_length() - 1
            path.append(q)
            ans = search(required & keep_groups[q], live & keep_rows[q])
            if ans is not None:
                return ans
            path.pop()
        return None

    return search(primary, (1 << len(rows)) - 1)


def verify(n, edges, L, k, tree, perms, colors, proof):
    # Independent verifier. No SAT rows, bit masks, conflict tables, solver
    # heuristic or solver calls. First build the colored unrestricted lift.
    tick()
    m = len(edges)
    require(L == 3 and 2 <= n <= 8 and 0 <= m - n + 1 <= 6, "range")
    require(len(perms) == len(colors) == m, "wrong assignment length")
    inc = [[] for _ in range(n)]
    adj = [[] for _ in range(n)]
    multiplicity = {}
    seen = set()
    for e, (u, v) in enumerate(edges):
        tick()
        require(0 <= u < v < n, "invalid oriented base edge")
        inc[u].append(e)
        inc[v].append(e)
        multiplicity[u, v] = multiplicity.get((u, v), 0) + 1
        require(multiplicity[u, v] <= 3, "multiplicity")
        if e in tree:
            adj[u].append(v)
            adj[v].append(u)
        require(sorted(perms[e]) == list(range(L)), "not a permutation")
        require(len(colors[e]) == L, "missing colors")
        for i, j in enumerate(perms[e]):
            tick()
            c = colors[e][i]
            require(0 <= c < k, "invalid color")
            for vc in ((u, i, c), (v, j, c)):
                require(vc not in seen, "improper lifted coloring")
                seen.add(vc)
    require(k == max(map(len, inc)), "incorrect Delta")
    reached, stack = {0}, [0]
    while stack:
        tick()
        for v in adj[stack.pop()]:
            if v not in reached:
                reached.add(v)
                stack.append(v)
    require(len(tree) == n - 1 and len(reached) == n, "not a spanning tree")

    # Read a splitting refutation directly against partially built colored
    # translation covers. At each node the indicated slot MUST be filled in
    # any completion. Check a child for EVERY legal way to fill it. An empty
    # slot with no legal filling is a proved leaf. No trusted leaf verdicts.
    anchor = next(v for v in range(n) if len(inc[v]) == k)
    used_slots, used_colors = set(), set()
    shifts = [0 if e in tree else None for e in range(m)]
    pos = 0

    def refute():
        nonlocal pos
        tick()
        require(pos + 2 <= len(proof), "truncated refutation")
        g = proof[pos] + 256 * proof[pos + 1]
        pos += 2
        if g < 2 * m * L:
            stub, h = divmod(g, L)
            e, side = divmod(stub, 2)
            require((e, side, h) not in used_slots, "stub already filled")
            at, candidates, palette = edges[e][side], (e,), range(k)
        else:
            vh, c = divmod(g - 2 * m * L, k)
            at, h = divmod(vh, L)
            require(at < n and len(inc[at]) == k, "nonmandatory color slot")
            require((at, h, c) not in used_colors, "color already used")
            candidates, palette = inc[at], (c,)

        for e in candidates:
            tick()
            u, v = edges[e]
            old = shifts[e]
            for i in ((h,) if u == at else range(L)):
                tail = (e, 0, i)
                if tail in used_slots:
                    continue
                for j in ((h,) if v == at else range(L)):
                    head = (e, 1, j)
                    s = (j - i) % L
                    if head in used_slots or (old is not None and old != s):
                        continue
                    for c in palette:
                        tick()
                        if (u == anchor and i == 0) or (v == anchor and j == 0):
                            if c != inc[anchor].index(e):
                                continue
                        x, y = (u, i, c), (v, j, c)
                        if x in used_colors or y in used_colors:
                            continue
                        shifts[e] = s
                        used_slots.update((tail, head))
                        used_colors.update((x, y))
                        refute()
                        used_colors.remove(x)
                        used_colors.remove(y)
                        used_slots.remove(tail)
                        used_slots.remove(head)
                        shifts[e] = old

    refute()
    require(pos == len(proof), "spurious trailing proof nodes")


def test_case(d, edges, tree):
    global DEADLINE
    k, n = max(d), len(d)
    if solve(edges, d, tree, 1, False) is not None:
        return None  # The base coloring lifts.
    if odd_obstruction(n, edges, k):
        return None
    model = solve(edges, d, tree, 3, False)
    if model is None:
        return None
    proof = bytearray()
    if solve(edges, d, tree, 3, True, proof) is not None:
        return None

    perms = [[-1] * 3 for _ in edges]
    colors = [[-1] * 3 for _ in edges]
    for e, i, j, c in model:
        tick()
        perms[e][i], colors[e][i] = j, c

    DEADLINE = START + 880  # Extra verification time; still leave output margin.
    verify(n, edges, 3, k, tree, perms, colors, proof)
    tick()
    packed = base64.b64encode(zlib.compress(proof, 1)).decode("ascii")
    return {
        "n": n, "ell": 3, "Delta": k, "oriented_edges": edges,
        "permutations": perms, "colors_by_tail_sheet": colors,
        "translation_unsat": {
            "identity_tree_edge_indices": sorted(tree),
            "color_pin": "At sheet 0 of the least maximum-degree vertex, "
                         "incident edges in index order have colors 0 through Delta-1.",
            "format": "Base64 of zlib of preorder unsigned little-endian 16-bit "
                      "group IDs; all indices are zero-based. With m edges, L=ell, "
                      "k=Delta, (2*e+side)*L+h requests sheet h of edge e "
                      "(side 0 tail, 1 head); 2*m*L+(v*L+h)*k+c requests color c "
                      "at (v,h), allowed only at degree k. The requested slot must "
                      "be unfilled. Children are all legal single colored links "
                      "filling it, in lexicographic (edge,tail sheet,head sheet,color) "
                      "order, respecting the tree, pins, partial shifts, bijectivity "
                      "and color conflicts. No legal link means no children.",
            "data": packed
        }
    }


def main():
    buckets = []
    witness = None
    status = "none_found"
    note = "Every counted graph has equal minima."
    try:
        # Increasing edge count, then increasing number of non-tree edges:
        # fewer lifted edges first, then fewer free permutation choices.
        for m in range(1, 14):
            tick()
            for rank in range(7):
                tick()
                n = m - rank + 1
                if not (2 <= n <= 8) or 2 * m > 3 * n * (n - 1):
                    continue
                rec = [n, m, 0, "prefix"]
                buckets.append(rec)
                try:
                    for d, edges, tree in graphs(n, m):
                        tick()
                        witness = test_case(d, edges, tree)
                        rec[2] += 1
                        if witness is not None:
                            status = "counterexample"
                            note = "Direct verification proves a_3 = Delta < s_3."
                            break
                    else:
                        rec[3] = "all"
                except ProofLimit:
                    # Do not count this case or claim the rest of its bucket.
                    rec[3] = "proof-limited prefix"
                    note = "Proof-limited bucket suffixes are excluded from coverage."
                if witness is not None:
                    break
            if witness is not None:
                break
    except OutOfTime:
        note = "The wall-time budget expired and only fully decided cases are counted."
    except Exception as exc:
        status, witness = "error", None
        note = "Search or verification failed: {}: {}.".format(type(exc).__name__, exc)

    checked = (
        "ell=3, connected loopless multigraphs, multiplicities 0..3, "
        "2<=n<=8, 0<=m-n+1<=6. Each [n,m,t,state] counts exactly the first t "
        "admissible matrices of that bucket, in descending lexicographic order "
        "of (degree sequence, row-major strict upper triangle). Degrees are "
        "nonincreasing; in row i, columns j>i of equal degree agreeing in all "
        "rows before i have nonincreasing entries in column order. Only "
        "connected matrices are counted. 'all' covers the bucket up to "
        "isomorphism; counts need not be isomorphism-class counts. Buckets: "
        + json.dumps(buckets, separators=(",", ":"))
    )
    print(json.dumps({"status": status, "checked": checked,
                      "witness": witness, "note": note}, separators=(",", ":")))


if __name__ == "__main__":
    main()
```
