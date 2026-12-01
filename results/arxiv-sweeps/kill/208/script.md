```python
import sys
import time

START = time.monotonic()
sys.dont_write_bytecode = True

import json
from functools import lru_cache
from itertools import combinations, product

SEARCH_END = START + 865
VERIFY_END = START + 887
pop = getattr(int, "bit_count", lambda x: bin(x).count("1"))


class Deadline(Exception):
    pass


def tick(limit=SEARCH_END):
    if time.monotonic() >= limit:
        raise Deadline


def vertices(mask):
    while mask:  # At most ten vertices.
        b = mask & -mask
        yield b.bit_length() - 1
        mask ^= b


def edges_of(a):
    return [(u, v) for u in range(len(a)) for v in range(u + 1, len(a))
            if a[u] & (1 << v)]


def blocks():
    # Trees first, then increasing cycle rank; smaller order breaks ties.
    # Defer the two already-reported triangulation blocks until the end.
    for reported in (False, True):
        for rank in range(16):
            for n in (9, 10):
                m = n - 1 + rank
                if m <= 3 * n - 6 and (m == 3 * n - 6) == reported:
                    yield n, m


def degree_sequences(n, m):
    def visit(prefix, k, total, cap):
        if not k:
            if not total:
                yield prefix
            return
        lo = max(1, (total + k - 1) // k)
        hi = min(cap, total - k + 1)
        for d in range(hi, lo - 1, -1):
            tick()
            yield from visit(prefix + (d,), k - 1, total - d, d)

    yield from visit((), n, 2 * m, n - 1)


def realizations(d):
    # Degree-sorted labels. Within a consecutive group of future vertices
    # identical on all earlier rows and equal in degree, put this row's
    # neighbours first. Permuting that group preserves every earlier row,
    # so every isomorphism class survives; some have multiple encodings.
    n = len(d)
    a = [0] * n

    def visit(i):
        if i == n:
            yield tuple(a)
            return
        old = a[i]
        cap = n - i - 1
        need = d[i] - pop(old)
        if not 0 <= need <= cap:
            return

        forced, optional = [], []
        later = 0
        for j in range(i + 1, n):
            r = d[j] - pop(a[j])
            if not 0 <= r <= cap:
                return
            if r == cap:
                forced.append(j)
            elif r:
                optional.append(j)
            if j > i + 1 and d[j] == d[j - 1] and a[j] == a[j - 1]:
                later |= 1 << j

        need -= len(forced)
        if not 0 <= need <= len(optional):
            return
        fixed = tuple(forced)
        fixed_mask = sum(1 << j for j in fixed)
        bit = 1 << i
        for extra in combinations(optional, need):
            tick()
            mask = fixed_mask | sum(1 << j for j in extra)
            if mask & later & ~(mask << 1):
                continue
            chosen = fixed + extra
            a[i] = old | mask
            for j in chosen:
                a[j] |= bit
            yield from visit(i + 1)
            for j in chosen:
                a[j] ^= bit
            a[i] = old

    yield from visit(0)


def connected(a):
    seen = todo = 1
    while todo:
        b = todo & -todo
        new = a[b.bit_length() - 1] & ~seen
        todo = (todo ^ b) | new
        seen |= new
    return pop(seen) == len(a)


@lru_cache(maxsize=2048)
def planar_core(a):
    active = sum(bool(h) for h in a)
    if active <= 4:
        return True
    edges = edges_of(a)
    if len(edges) > 3 * active - 6:
        return False

    # Strong Hanani-Tutte: planarity is equivalent to an independently
    # even drawing. Start with generic convex-position chords in label
    # order. A finger move of edge i past vertex x toggles precisely its
    # crossing parities with edges incident to x (among independent pairs).
    # These switches generate all changes of independent crossing parity:
    # deform each edge with the vertex positions fixed. Thus solve one
    # GF(2) equation per independent pair. Bit zero is the right-hand side.
    n = len(a)
    basis = {}
    for i, (u, v) in enumerate(edges):
        for j in range(i):
            tick()
            x, y = edges[j]
            if u == x or u == y or v == x or v == y:
                continue
            row = (((1 << x) | (1 << y)) << (1 + n * i))
            row |= (((1 << u) | (1 << v)) << (1 + n * j))
            row |= int((u < x < v) != (u < y < v))
            while row > 1:
                tick()
                p = row.bit_length()
                if p not in basis:
                    basis[p] = row
                    break
                row ^= basis[p]
            if row == 1:
                return False
    return True


def planar(a):
    # A connected graph of cycle rank <= 3 contains neither Kuratowski
    # subdivision. Deleting leaves and suppressing degree-two vertices
    # (merging any parallel edges) also preserve planarity in both directions.
    if sum(map(pop, a)) <= 2 * (len(a) + 2):
        return True
    b = list(a)
    while True:
        tick()
        for i, h in enumerate(b):
            if 0 < pop(h) <= 2:
                for j in vertices(h):
                    b[j] = (b[j] & ~(1 << i)) | (h & ~(1 << j))
                b[i] = 0
                break
        else:
            return planar_core(tuple(b))


def maximal_independent(vs, a):
    # Pivoted Bron-Kerbosch on the implicit complement induced by vs.
    def visit(chosen, p, x):
        if not p:
            if not x:
                yield chosen
            return
        pivot = (p | x) & -(p | x)
        todo = p & (pivot | a[pivot.bit_length() - 1])
        while todo:
            tick()
            b = todo & -todo
            todo ^= b
            p ^= b
            compatible = ~(b | a[b.bit_length() - 1])
            yield from visit(chosen | b, p & compatible, x & compatible)
            x |= b

    yield from visit(0, vs, 0)


def colourable(vs, k, proper, hyper):
    if pop(vs) <= k:
        return True  # Give every remaining vertex a distinct value.
    conflict = list(proper)
    for h in hyper:
        if not (h & ~vs):  # Not yet hit by a higher colour.
            for v in vertices(h):
                conflict[v] |= h ^ (1 << v)
    if k == 1:
        return not any(conflict[v] & vs for v in vertices(vs))

    # The current highest class must be independent in conflict. It can
    # be enlarged to a maximal such class: promoting a compatible vertex
    # preserves properness and either leaves a maximum alone or makes
    # that vertex its unique new maximum. Higher classes are unaffected.
    for top in maximal_independent(vs, conflict):
        tick()
        if colourable(vs ^ top, k - 1, proper, hyper):
            return True
    return False


def admits(a):
    # Strict reading: one common S, numerical maxima, unused colours
    # allowed. Only an empty N(s) is exempt from the psi maximum test.
    # Independence plus closed-neighbourhood domination is exactly
    # maximal independence. All constraints are componentwise, so a
    # connected negative instance suffices.
    n = len(a)
    all_v = (1 << n) - 1
    empty = (0,) * n
    for s in maximal_independent(all_v, a):
        tick()
        closed = tuple((h | (1 << v)) & s for v, h in enumerate(a))
        if colourable(s, 3, empty, closed):
            open_sets = tuple(a[v] for v in vertices(s) if a[v])
            if colourable(all_v ^ s, 4, a, open_sets):
                return True
    return False


def plane_faces(nb, first_edge):
    # Independent constructive planarity verification. Start with one
    # embedded edge. A new leaf goes into a face corner; an old-to-old
    # edge splits a face between two occurrences on its boundary walk.
    # Store only embeddings on the current recursion path.
    u, v = first_edge
    seen = {u, v}
    steps = []
    while len(seen) < len(nb):
        tick(VERIFY_END)
        w = max((i for i in range(len(nb)) if i not in seen),
                key=lambda i: (len(nb[i] & seen), -i))
        old = sorted(nb[w] & seen)
        if not old:
            raise ValueError("candidate is disconnected")
        for j, z in enumerate(old):
            steps.append((z, w, j == 0))
        seen.add(w)

    def insert(k, faces):
        tick(VERIFY_END)
        if k == len(steps):
            return faces
        x, y, fresh = steps[k]
        for j, f in enumerate(faces):
            others = faces[:j] + faces[j + 1:]
            for pos, z in enumerate(f):
                tick(VERIFY_END)
                if z != x:
                    continue
                r = f[pos:] + f[:pos]
                if fresh:
                    out = insert(k + 1, others + ((x, y) + r,))
                    if out is not None:
                        return out
                else:
                    for t, end in enumerate(r):
                        tick(VERIFY_END)
                        if end == y:
                            out = insert(k + 1, others + (r[:t + 1], (x,) + r[t:]))
                            if out is not None:
                                return out
        return None

    return insert(0, ((u, v),))


def unique_max(values):
    values = tuple(values)
    return bool(values) and values.count(max(values)) == 1


def verify(n, edges):
    # Rebuild from the reporting format. No selector generator, colour
    # recursion, symmetry reduction, or planarity filter is reused.
    nb = [set() for _ in range(n)]
    for u, v in edges:
        if not 0 <= u < v < n or v in nb[u]:
            raise ValueError("candidate is not a simple graph on the reported labels")
        nb[u].add(v)
        nb[v].add(u)
    faces = plane_faces(nb, edges[0])
    if faces is None:
        raise ValueError("candidate has no plane embedding")

    failed_phi = failed_psi = 0
    for size in range(n + 1):
        for sel in combinations(range(n), size):
            tick(VERIFY_END)
            s = set(sel)
            if any(nb[v] & s for v in sel):
                continue
            closed = [(nb[v] | {v}) & s for v in range(n)]
            if not all(closed):
                continue
            for values in product((1, 2, 3), repeat=size):
                tick(VERIFY_END)
                phi = dict(zip(sel, values))
                if all(unique_max(phi[w] for w in h) for h in closed):
                    break
            else:
                failed_phi += 1
                continue

            outside = tuple(v for v in range(n) if v not in s)
            proper = [(x, y) for x, y in edges if x not in s and y not in s]
            for values in product((1, 2, 3, 4), repeat=len(outside)):
                tick(VERIFY_END)
                psi = dict(zip(outside, values))
                if (all(psi[x] != psi[y] for x, y in proper)
                        and all(not nb[v] or unique_max(psi[w] for w in nb[v])
                                for v in sel)):
                    raise ValueError("direct verification found a valid selector and maps")
            failed_psi += 1

    return {"n": n, "edges": edges, "oriented_face_walks": faces,
            "selectors_failing_phi": failed_phi,
            "selectors_passing_phi_but_failing_psi": failed_psi}


def run():
    full = []
    current = None
    count = 0
    verifying = False

    def report(status, note, witness=None):
        checked = ("Connected simple planar graphs; completed blocks "
                   "(vertices,edges,encodings), exhaustive up to isomorphism: "
                   + str(full))
        if current is not None:
            checked += (f"; in block {current}, the first {count} planar connected "
                        "encodings in descending degree-sequence lexicographic order "
                        "then realizations() row order")
        checked += "; distinct encodings may represent the same isomorphism class"
        return dict(status=status, checked=checked, witness=witness, note=note)

    try:
        for n, m in blocks():
            current, count = (n, m), 0
            for d in degree_sequences(n, m):
                tick()
                for a in realizations(d):
                    tick()
                    if not connected(a) or not planar(a):
                        continue
                    if not admits(a):
                        verifying = True
                        witness = verify(n, edges_of(a))
                        count += 1
                        return report("counterexample",
                                      "Every independent dominating set fails at least one required map.",
                                      witness)
                    count += 1
            full.append((n, m, count))
            current = None
        return report("none_found", "The scheduled blocks were exhausted without a counterexample.")
    except Deadline:
        if verifying:
            return report("none_found", "Time expired during independent verification, so no witness is reported.")
        return report("none_found", "The search reached its wall-time cutoff without a verified counterexample.")
    except Exception as exc:
        return report("error", f"Search failed with {type(exc).__name__}: {exc}.")


if __name__ == "__main__":
    print(json.dumps(run(), separators=(",", ":"), allow_nan=False))
```
