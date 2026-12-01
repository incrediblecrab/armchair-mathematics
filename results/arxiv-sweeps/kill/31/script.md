```python
import time

START = time.monotonic()
SEARCH_END = START + 845
VERIFY_END = START + 890

import json
from fractions import Fraction
from itertools import combinations

MAX_N = 10
pop = getattr(int, "bit_count", lambda x: bin(x).count("1"))


class Deadline(Exception):
    pass


def poll(end=SEARCH_END):
    if time.monotonic() >= end:
        raise Deadline


def indices(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


class Cube:
    """Bit position s represents the vertex subset with mask s."""

    def __init__(self, n):
        self.n = n
        size = 1 << n
        self.all = (1 << size) - 1
        self.sub = [1] * size
        self.level = [0] * (n + 2)
        for s in range(size):
            if s:
                b = s & -s
                t = self.sub[s ^ b]
                self.sub[s] = t | (t << b)
            self.level[pop(s)] |= 1 << s
        self.axes = [(1 << v, self.sub[(size - 1) ^ (1 << v)])
                     for v in range(n)]

    def up(self, family):
        """Sets obtained by adding exactly one new vertex."""
        out = 0
        for b, missing_b in self.axes:
            out |= (family & missing_b) << b
        return out

    def cliques(self, graph):
        family = 1
        for v, neighbors in enumerate(graph):
            family |= (family & self.sub[neighbors]) << (1 << v)
        return family


def canonical(graph):
    """Exact isomorphism key by partition refinement and individualization."""
    def visit(part):
        poll()
        while True:
            refined = []
            for block in part:
                if not block & (block - 1):
                    refined.append(block)
                    continue
                groups = {}
                for v in indices(block):
                    sig = tuple(pop(graph[v] & c) for c in part)
                    groups[sig] = groups.get(sig, 0) | (1 << v)
                refined.extend(groups[k] for k in sorted(groups))
            if len(refined) == len(part):
                break
            part = refined

        choices = [(pop(c), j) for j, c in enumerate(part) if c & (c - 1)]
        if not choices:
            key = 0
            for j, b in enumerate(part):
                row = graph[b.bit_length() - 1]
                for c in part[:j]:
                    key = (key << 1) | int(bool(row & c))
            return key

        _, j = min(choices)
        block = part[j]
        vertices = list(indices(block))
        reps = []
        for v in vertices:
            # Swapping twins fixes every other vertex, hence the partition.
            if not any(((graph[u] ^ graph[v]) & ~((1 << u) | (1 << v))) == 0
                       for u in reps):
                reps.append(v)
        if len(reps) == 1:
            return visit(part[:j] + [1 << v for v in vertices] + part[j + 1:])
        return min(visit(part[:j] + [1 << v, block ^ (1 << v)] + part[j + 1:])
                   for v in reps)

    degrees = {}
    for v, row in enumerate(graph):
        d = pop(row)
        degrees[d] = degrees.get(d, 0) | (1 << v)
    return visit([degrees[d] for d in sorted(degrees)])


def extensions(graph, cube):
    # Every nonempty chordal graph can lose a simplicial vertex and remain
    # chordal. Choose one of minimum degree among its simplicial vertices.
    cliques = cube.cliques(graph)
    low = [0] * (len(graph) + 1)
    for v, row in enumerate(graph):
        if (cliques >> row) & 1:
            low[pop(row) + 1] |= 1 << v
    for d in range(1, len(low)):
        low[d] |= low[d - 1]

    new_bit = 1 << len(graph)
    for s in indices(cliques):
        poll()
        # Outside s, neighborhoods are unchanged. Inside s, the new degree
        # is at least |s|. Thus this pruning retains a parent for every class.
        if low[pop(s)] & ~s:
            continue
        yield tuple(row | new_bit if s & (1 << v) else row
                    for v, row in enumerate(graph)) + (s,)


def boundary_profile(layer, relative):
    """Return rational rank and one nonunit diagonal magnitude (0 if none)."""
    rows = []
    for s in indices(layer):
        row = {}
        sign = 1
        for v in indices(s):
            facet = s ^ (1 << v)
            if (relative >> facet) & 1:
                row[facet] = sign
            sign = -sign
        if row:
            rows.append(row)

    # Diagonalize over Z by unimodular operations. Smith divisibility order
    # is unnecessary: rank drops modulo p iff p divides a nonzero diagonal.
    rank = nonunit = 0
    while rows:
        pivot = rows.pop(min(range(len(rows)), key=lambda j: len(rows[j])))
        col = min(pivot, key=lambda j: abs(pivot[j]))
        while True:
            poll()
            a = pivot[col]
            swapped = False
            for k, row in enumerate(rows):
                b = row.get(col, 0)
                if not b:
                    continue
                q, rem = divmod(b, a)
                if q:
                    for j, x in pivot.items():
                        z = row.get(j, 0) - q * x
                        if z:
                            row[j] = z
                        else:
                            del row[j]
                if rem:
                    pivot, rows[k] = row, pivot
                    swapped = True
                    break
            if swapped:
                continue

            # The pivot column is now zero off the pivot row. Reducing
            # another column by it consequently changes only the pivot row.
            j = next((j for j, x in pivot.items() if x % a), None)
            if j is not None:
                pivot[j] %= a
                col = j
                continue
            # All remaining pivot-row entries can now be cleared exactly.
            rank += 1
            if not nonunit and abs(a) > 1:
                nonunit = abs(a)
            break
        rows = [row for row in rows if row]
    return rank, nonunit


def obstruction(graph, cube):
    faces = cube.cliques(graph)
    faces |= cube.up(faces)
    faces |= cube.up(faces)
    bad = cube.all ^ faces
    if not bad:
        return None
    minimal = bad & ~cube.up(bad)
    h = next(k - 1 for k in range(cube.n, 0, -1) if minimal & cube.level[k])
    high = sum(cube.level[h + 1:])

    # Quotient by the closed star of one vertex. It is nonempty and
    # contractible, so relative homology equals reduced homology in i >= 0.
    best = None
    for bit, missing in cube.axes:
        cells = faces & missing & ~(faces >> bit)
        upper = cells & high
        if not upper:
            return None
        score = (pop(upper), pop(cells))
        if best is None or score < best:
            best, relative = score, cells

    layers = [relative & level for level in cube.level]
    profiles = {}
    for k in range(h + 1, cube.n + 1):
        if not layers[k]:
            continue
        for j in (k, k + 1):
            if j not in profiles:
                profiles[j] = boundary_profile(layers[j], relative)
        r, a = profiles[k]
        s, b = profiles[k + 1]
        betti = pop(layers[k]) - r - s
        if betti < 0:
            raise ArithmeticError("negative rational Betti number")
        if betti:
            return h, k - 1, 0
        # Both adjacent ranks matter, including a drop in the outgoing
        # boundary due to integral torsion in the preceding homology degree.
        if a or b:
            return h, k - 1, a or b
    return None


def prime_divisor(m):
    if m % 2 == 0:
        return 2
    d = 3
    while d * d <= m:
        poll(VERIFY_END)
        if m % d == 0:
            return d
        d += 2
    return m


def field_rank(simplices, p):
    """Independent field elimination on ordinary augmented boundary columns."""
    basis = {}
    for s in simplices:
        col = {s[:j] + s[j + 1:]: (-1 if j % 2 else 1)
               for j in range(len(s))}
        while col:
            poll(VERIFY_END)
            t = min(col)
            a = col[t]
            if t not in basis:
                if p:
                    inv = pow(a % p, p - 2, p)
                    basis[t] = {u: x * inv % p for u, x in col.items()}
                else:
                    inv = Fraction(1, 1) / a
                    basis[t] = {u: x * inv for u, x in col.items()}
                break
            for u, x in basis[t].items():
                z = col.get(u, 0) - a * x
                if p:
                    z %= p
                if z:
                    col[u] = z
                else:
                    col.pop(u, None)
    return len(basis)


def verify(w):
    vertices = tuple(range(w["n"]))
    edges = set(map(tuple, w["edges"]))
    faces = set()
    h = 0
    for k in range(len(vertices) + 1):
        for s in combinations(vertices, k):
            poll(VERIFY_END)
            if k >= 4:
                adj = {v: set() for v in s}
                for u, v in combinations(s, 2):
                    if (u, v) in edges:
                        adj[u].add(v)
                        adj[v].add(u)
                if all(len(ns) == 2 for ns in adj.values()):
                    stack = [s[0]]
                    reached = set(stack)
                    while stack:
                        fresh = adj[stack.pop()] - reached
                        reached.update(fresh)
                        stack.extend(fresh)
                    if len(reached) == k:
                        raise ValueError("witness contains an induced cycle")

            # Explicitly try deleting zero, one, or two vertices.
            if any(all(edge in edges for edge in combinations(kept, 2))
                   for d in range(min(2, k) + 1)
                   for kept in combinations(s, k - d)):
                faces.add(s)
            elif all(s[:j] + s[j + 1:] in faces for j in range(k)):
                h = max(h, k - 1)

    i = w["i"]
    if h != w["h"] or i < h:
        raise ValueError("witness fails the Helly threshold")
    p = 0
    if w["field"] != "Q":
        p = int(w["field"].split("_")[1])
        if p < 2:
            raise ValueError("invalid characteristic")
        d = 2
        while d * d <= p:
            poll(VERIFY_END)
            if p % d == 0:
                raise ValueError("composite characteristic")
            d += 1

    U = tuple(w["U"])
    if U != tuple(sorted(set(U))) or not set(U).issubset(vertices):
        raise ValueError("invalid induced vertex set")
    chains = [s for s in combinations(U, i + 1) if s in faces]
    higher = (s for s in combinations(U, i + 2) if s in faces)
    betti = len(chains) - field_rank(chains, p) - field_rank(higher, p)
    if betti <= 0:
        raise ValueError("direct reduced homology does not verify the witness")
    return betti


def search():
    done = partial = 0
    verifying = False

    def result(status, note, witness=None):
        checked = f"All chordal graph isomorphism classes on 0 through {done} vertices"
        if partial:
            checked += (f", then the first {partial} distinct classes on {done + 1}"
                        " vertices in this script's deterministic extension order")
        checked += "; testing the equality over all fields, including all induced restrictions"
        return dict(status=status, checked=checked, witness=witness, note=note)

    try:
        # A minimal nonface induces a simplex boundary, so L >= h. Also
        # h(X[U]) <= h(X), and restriction commutes with the construction.
        # Thus a proper-U obstruction would already fail on a smaller graph.
        parents = [()]
        previous = Cube(0)
        for n in range(1, MAX_N + 1):
            cube = Cube(n)
            seen = set()
            following = []
            for parent in parents:
                for graph in extensions(parent, previous):
                    key = canonical(graph)
                    if key in seen:
                        continue
                    seen.add(key)
                    hit = obstruction(graph, cube)
                    if hit is not None:
                        verifying = True
                        h, i, m = hit
                        field = "F_" + str(prime_divisor(m)) if m else "Q"
                        w = {
                            "n": n,
                            "edges": [[u, v] for u, v in combinations(range(n), 2)
                                      if graph[u] & (1 << v)],
                            "h": h, "U": list(range(n)), "field": field, "i": i,
                        }
                        w["reduced_betti"] = verify(w)
                        partial += 1
                        return result("counterexample",
                                      "Direct verification found nonzero reduced homology at or above the Helly dimension.", w)
                    partial += 1
                    if n < MAX_N:
                        following.append(graph)
            done, partial = n, 0
            parents, previous = following, cube
        return result("none_found", "The search completed through order ten.")
    except Deadline:
        if verifying:
            return result("error", "A candidate could not be independently verified before the deadline.")
        return result("none_found", "The time budget expired after the stated prefix.")
    except Exception as exc:
        return result("error", f"The search stopped with {type(exc).__name__}: {exc}.")


if __name__ == "__main__":
    print(json.dumps(search(), separators=(",", ":")))
```
