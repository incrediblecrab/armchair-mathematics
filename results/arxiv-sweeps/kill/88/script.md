```python
import time

START = time.monotonic()
deadline = START + 840  # Reserve time for independent verification and output.

import itertools
import json


class Deadline(Exception):
    pass


def tick():
    if time.monotonic() >= deadline:
        raise Deadline


popcount = getattr(int, "bit_count", lambda x: bin(x).count("1"))


def has_clique(pool, size, neighbors):
    tick()
    if size == 1:
        return bool(pool)
    while popcount(pool) >= size:
        tick()
        bit = pool & -pool
        pool ^= bit
        if has_clique(pool & neighbors[bit.bit_length() - 1], size - 1, neighbors):
            return True
    return False


def survives_deletions(rows, incoming, a):
    n = len(rows)
    full = (1 << n) - 1
    # A failed ordered reachability pair after fewer deletions can be retained
    # while padding the deletion set to size a, since a <= n-2.
    for deleted in itertools.combinations(range(n), a):
        tick()
        live = full ^ sum(1 << v for v in deleted)
        for adj in (rows, incoming):
            seen = todo = live & -live
            while todo and seen != live:
                tick()
                bit = todo & -todo
                new = adj[bit.bit_length() - 1] & live & ~seen
                todo = (todo ^ bit) | new
                seen |= new
            if seen != live:
                return False
    return True


def cycle_clause(lo, hi, incoming, c, budget):
    """Optional arcs of one cycle longer than c, or None if none fits budget."""
    n = len(hi)
    full = (1 << n) - 1
    optional = []

    def walk(u, unused, length, left):
        tick()
        if length > c:
            if lo[u] & root:
                return tuple(optional)
            if left and hi[u] & root:
                return tuple(optional) + ((u, root),)
        if not (unused & incoming[s]):
            return None

        for cost, choices in ((0, unused & lo[u]),
                              (1, unused & hi[u] & ~lo[u] if left else 0)):
            while choices:
                tick()
                bit = choices & -choices
                choices ^= bit
                if cost:
                    optional.append((u, bit))
                result = walk(bit.bit_length() - 1, unused ^ bit,
                              length + 1, left - cost)
                if cost:
                    optional.pop()
                if result is not None:
                    return result
        return None

    # Start each cycle at its least label. Only the current path is stored.
    for s in range(n - c):
        tick()
        root = 1 << s
        result = walk(s, full ^ ((root << 1) - 1), 1, budget)
        if result is not None:
            return result
    return None


def solve(lo, hi, a, c, forks):
    # One Boolean per ordered nonloop arc: lo means required, hi means allowed.
    n = len(hi)
    full = (1 << n) - 1
    k = a + 1
    while True:
        tick()
        incoming = [sum(((hi[u] >> v) & 1) << u for u in range(n))
                    for v in range(n)]
        for u in range(n):
            tick()
            outdeg, indeg = popcount(hi[u]), popcount(incoming[u])
            if min(outdeg, indeg) < k:
                return None
            if outdeg == k:
                lo[u] = hi[u]
            if indeg == k:
                for v in range(n):
                    if incoming[u] & (1 << v):
                        lo[v] |= 1 << u

        # Strict reading: a single arc does not exclude an alpha_2 pair.
        # Test alpha_2 <= a, not equality, together with kappa >= a+1.
        nonmutual = [full ^ ((1 << u) | (hi[u] & incoming[u]))
                     for u in range(n)]
        if has_clique(full, a + 1, nonmutual):
            return None
        for u in range(n):
            tick()
            bu = 1 << u
            for v in range(u):
                bv = 1 << v
                if not (hi[u] & bv and hi[v] & bu):
                    continue
                if lo[u] & bv and lo[v] & bu:
                    continue
                # Losing this reciprocal pair would create an (a+1)-set.
                if has_clique(nonmutual[u] & nonmutual[v], a - 1, nonmutual):
                    lo[u] |= bv
                    lo[v] |= bu

        clause = cycle_clause(lo, hi, incoming, c, 1)
        if clause is None:
            if not survives_deletions(hi, incoming, a):
                return None
            clause = cycle_clause(lo, hi, incoming, c, n)
            if clause is None:
                return hi
        if not clause:
            return None  # A wholly required cycle is already too long.
        if len(clause) == 1:
            u, bit = clause[0]
            hi[u] &= ~bit
            continue

        # Disjoint branches according to the first absent arc of this cycle.
        forks.append(0)
        for u, bit in clause:
            tick()
            child = hi.copy()
            child[u] &= ~bit
            result = solve(lo.copy(), child, a, c, forks)
            if result is not None:
                return result
            lo[u] |= bit
            forks[-1] += 1
        forks.pop()
        return None


def pattern_bounds(n, a, c, word):
    digits = [0] * c
    for i in range(c - 1, -1, -1):
        word, digits[i] = divmod(word, 3)

    # Label a longest cycle 0,...,c-1, and one outside vertex x=c.
    # Gap i cannot have BOTH i->x and x->(i+1), or x could be inserted.
    # Rotate the cycle to put this word in its least rotation.
    need = a + 1 - (n - c - 1)
    if digits.count(1) < need or digits.count(2) < need:
        return None
    if any(digits[i:] + digits[:i] < digits for i in range(1, c)):
        return None

    full = (1 << n) - 1
    lo = [0] * n
    hi = [full ^ (1 << u) for u in range(n)]
    for i, d in enumerate(digits):
        successor = 1 << ((i + 1) % c)
        lo[i] |= successor
        if d == 1:
            lo[i] |= 1 << c
        else:
            hi[i] &= ~(1 << c)
        if d == 2:
            lo[c] |= successor
        else:
            hi[c] &= ~successor
    return lo, hi


def search(done, cursor, forks):
    # No finite exhaustive range was reported. Start with the smallest n
    # in the suggested range; make no coverage claim for unscheduled cases.
    for n in range(7, 12):
        tick()
        for a in range(2, (n - 3) // 2 + 1):
            tick()
            # Minimum outdegree is >= a+1. All outneighbors of the last
            # vertex of a longest simple path are earlier on it, giving a
            # cycle of length >= a+2. A non-Hamiltonian graph thus occurs
            # in one of these circumference slices, regardless of whether
            # it has cycles of any of the intervening lengths.
            for c in range(a + 2, n):
                tick()
                cursor[:] = [n, a, c, 0]
                for word in range(3 ** c):
                    tick()
                    bounds = pattern_bounds(n, a, c, word)
                    if bounds is not None:
                        rows = solve(*bounds, a, c, forks)
                        if rows is not None:
                            return n, a, rows
                    cursor[3] = word + 1
            done.append((n, a))
            cursor.clear()
    return None


def verify(n, a, arcs):
    # Independent definition-level checks on the actual output arc list.
    vertices = tuple(range(n))
    edges = set(arcs)
    if len(edges) != len(arcs) or any(
        u not in vertices or v not in vertices or u == v for u, v in arcs
    ):
        raise ValueError("invalid arc list")

    alpha = 0
    for size in range(n, 0, -1):
        tick()
        for subset in itertools.combinations(vertices, size):
            tick()
            if not any((u, v) in edges and (v, u) in edges
                       for u, v in itertools.combinations(subset, 2)):
                alpha = size
                break
        if alpha:
            break

    def strong(live):
        for source in live:
            tick()
            seen, stack = {source}, [source]
            while stack:
                tick()
                u = stack.pop()
                for v in live:
                    if v not in seen and (u, v) in edges:
                        seen.add(v)
                        stack.append(v)
            if seen != live:
                return False
        return True

    kappa = n - 1
    for size in range(n - 1):
        tick()
        for deleted in itertools.combinations(vertices, size):
            tick()
            if not strong(set(vertices).difference(deleted)):
                kappa = size
                break
        else:
            continue
        break
    if not (alpha <= a and kappa >= a + 1 and kappa >= alpha + 1):
        raise ValueError("connectivity or alpha_2 hypothesis failed")

    # Fix only the rotation, not the direction; test the closing arc too.
    for tail in itertools.permutations(vertices[1:]):
        tick()
        last = 0
        for v in tail:
            if (last, v) not in edges:
                break
            last = v
        else:
            if (last, 0) in edges:
                raise ValueError("directed Hamilton cycle exists")
    return alpha, kappa


def main():
    global deadline
    done, cursor, forks = [], [], []
    witness = None
    phase = "search"
    try:
        candidate = search(done, cursor, forks)
        if candidate is None:
            status = "none_found"
            note = "All scheduled cases were exhausted without a counterexample."
        else:
            phase = "verification"
            deadline = START + 890
            n, a, rows = candidate
            arcs = [(u, v) for u in range(n) for v in range(n)
                    if rows[u] & (1 << v)]
            alpha, kappa = verify(n, a, arcs)
            witness = {"n": n, "arcs": arcs, "alpha2": alpha, "kappa": kappa}
            status = "counterexample"
            note = "Independent subset, reachability and cyclic-order checks confirm the witness."
    except Deadline:
        if phase == "search":
            status = "none_found"
            note = "The search time budget expired without a verified counterexample."
        else:
            status = "error"
            note = "Independent verification timed out, so no witness is reported."
    except Exception as exc:
        status = "error"
        note = f"The {phase} failed ({type(exc).__name__}: {exc})."

    checked = f"Completed (n,a) searches for alpha2<=a and kappa>=a+1: {done}"
    if cursor:
        n, a, c, w = cursor
        checked += (f"; at (n,a)=({n},{a}), exhausted circumferences [{a+2},{c})"
                    f" and, for circumference {c}, base-3 word codes [0,{w})"
                    " (cycle order, most significant trit first, least rotation;"
                    " 0=neither, 1=i->x, 2=x->successor(i))")
        if forks:
            checked += (f"; in word {w}, completed sibling counts along the"
                        f" current DFS branch, outermost first: {forks}")
    if witness is not None:
        checked += "; additionally verified the listed witness"
    print(json.dumps({"status": status, "checked": checked,
                      "witness": witness, "note": note}), flush=True)


if __name__ == "__main__":
    main()
```
