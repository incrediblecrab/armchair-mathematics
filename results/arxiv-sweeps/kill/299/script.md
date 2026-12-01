```python
import time

START = time.monotonic()
SEARCH_END = START + 875
VERIFY_END = START + 890

import json
from functools import lru_cache
from itertools import combinations

# The quoted evidence gives no numerical exhaustive cutoff. Search by
# increasing order, streaming the full subset table through n=8, then continue.
MAX_N = 12
KNOWN_TOTALS = (1, 1, 2, 4, 11, 34, 156, 1044, 12346, 274668, 12005168)


class Deadline(Exception):
    pass


def check(end=SEARCH_END):
    if time.monotonic() >= end:
        raise Deadline


try:
    pop = int.bit_count
except AttributeError:
    def pop(x):
        return bin(x).count("1")


def vertices(mask):
    # All individual masks and vertex-level scans have at most MAX_N vertices.
    while mask:
        bit = mask & -mask
        mask ^= bit
        yield bit.bit_length() - 1


def relabel_mask(mask, order):
    return sum(1 << i for i, v in enumerate(order) if mask & (1 << v))


@lru_cache(maxsize=2048)
def canonical(g):
    """Return invariant adjacency rows and a deterministic new-to-old order."""
    n = len(g)
    best = best_order = None

    def visit(cells):
        nonlocal best, best_order
        check()
        while len(cells) < n:
            check()
            refined = []
            for cell in cells:
                if not cell & (cell - 1):
                    refined.append(cell)
                    continue
                groups = {}
                for v in vertices(cell):
                    key = tuple(pop(g[v] & c) for c in cells)
                    groups[key] = groups.get(key, 0) | (1 << v)
                refined.extend(groups[k] for k in sorted(groups, reverse=True))
            if len(refined) == len(cells):
                break
            cells = tuple(refined)

        if len(cells) == n:
            order = tuple(c.bit_length() - 1 for c in cells)
            rows = tuple(relabel_mask(g[v], order) for v in order)
            if best is None or rows < best:
                best, best_order = rows, order
            return

        i = min((j for j, c in enumerate(cells) if c & (c - 1)),
                key=lambda j: pop(cells[j]))
        cell = cells[i]
        tried = []
        for v in vertices(cell):
            check()
            bit = 1 << v
            # This skips a branch only if a single transposition is an
            # automorphism preserving every current cell.
            if any(((g[u] ^ g[v]) & ~(bit | (1 << u))) == 0 for u in tried):
                continue
            tried.append(v)
            visit(cells[:i] + (bit, cell ^ bit) + cells[i + 1:])

    visit(((1 << n) - 1,))
    return best, best_order


def graphs(n):
    """Stream exactly one canonical representative per isomorphism class."""
    check()
    if n == 1:
        yield (0,)
        return

    top = 1 << (n - 1)
    for parent in graphs(n - 1):
        check()
        degrees = tuple(map(pop, parent))
        low = min(degrees)
        lowest = sum(1 << i for i, d in enumerate(degrees) if d == low)

        for mask in range(top):
            check()
            d = pop(mask)
            # The first canonical refinement orders degree blocks decreasingly.
            # Thus the deleted last vertex must have minimum degree in the child.
            if d > low + 1 or (d == low + 1 and (mask & lowest) != lowest):
                continue
            h = tuple(row | (top if mask & (1 << i) else 0)
                      for i, row in enumerate(parent)) + (mask,)
            child, _ = canonical(h)

            # Invert the construction on the canonical child, not on h.
            # Deleting its last vertex and canonically relabeling the rest
            # specifies ONE literal (parent, mask) pair, even with automorphisms.
            # That pair rebuilds the child, so accepting only it is exhaustive
            # and duplicate-free. Ineligible parents must still be extended.
            cut = tuple(row & (top - 1) for row in child[:-1])
            pred, order = canonical(cut)
            if pred == parent and relabel_mask(child[-1], order) == mask:
                yield child


def eligible(g):
    # Strictly exclude BOTH open and closed twins. Do not assume connectedness.
    return (0 not in g and len(set(g)) == len(g)
            and len({row | (1 << v) for v, row in enumerate(g)}) == len(g))


def locating(g, s, full):
    seen = set()
    for v in vertices(full ^ s):
        sig = g[v] & s
        if not sig or sig in seen:
            return False
        seen.add(sig)
    return True


def has_partition(g):
    n = len(g)
    full = (1 << n) - 1
    found = False
    # Exactly one side of each complementary pair omits vertex n-1.
    # Both sides must work, not necessarily minimally. For n>=2 a successful
    # pair automatically has two nonempty parts.
    for s in range(1 << (n - 1)):
        check()
        a = locating(g, s, full)
        if n <= 8:
            b = locating(g, full ^ s, full)
            found |= a and b  # Consume both table entries without storing the table.
        elif a and locating(g, full ^ s, full):
            return True
    return found


def verify(w):
    """Check the serialized edge list independently, with ordinary sets."""
    n = w["n"]
    vs = set(range(n))
    neighbors = [set() for _ in range(n)]
    for u, v in w["edges"]:
        check(VERIFY_END)
        if not (0 <= u < v < n) or v in neighbors[u]:
            raise ValueError("invalid or duplicate witness edge")
        neighbors[u].add(v)
        neighbors[v].add(u)

    for u in range(n):
        check(VERIFY_END)
        if not neighbors[u]:
            raise ValueError("witness has an isolate")
        for v in range(u):
            if (neighbors[u] == neighbors[v]
                    or (neighbors[u] | {u}) == (neighbors[v] | {v})):
                raise ValueError("witness has twins")

    def direct_ld(side):
        signatures = []
        for v in vs - side:
            check(VERIFY_END)
            sig = neighbors[v].intersection(side)
            if not sig or sig in signatures:
                return False
            signatures.append(sig)
        return True

    # No complement symmetry reduction and no reuse of the search's LD test.
    for size in range(n + 1):
        check(VERIFY_END)
        for subset in combinations(range(n), size):
            check(VERIFY_END)
            left = set(subset)
            if direct_ld(left) and direct_ld(vs - left):
                raise ValueError("independent verification found a partition")


def main():
    complete = []
    current = None
    processed = admitted = 0
    verifying = False
    witness = None
    status = "none_found"
    note = "Every eligible graph checked admitted a partition."

    try:
        for n in range(2, MAX_N + 1):
            current = n
            processed = admitted = 0
            check()
            for g in graphs(n):
                check()
                if eligible(g):
                    if not has_partition(g):
                        verifying = True
                        candidate = {
                            "n": n,
                            "edges": [[u, v] for u in range(n)
                                      for v in range(u + 1, n)
                                      if g[u] & (1 << v)],
                        }
                        verify(candidate)
                        witness = candidate
                        verifying = False
                        status = "counterexample"
                        note = "Independent edge-list verification ruled out every partition."
                    admitted += 1
                processed += 1
                if witness is not None:
                    break
            if witness is not None:
                break
            if n < len(KNOWN_TOTALS) and processed != KNOWN_TOTALS[n]:
                raise RuntimeError("unlabeled graph count mismatch at n=" + str(n))
            complete.append(f"{n}:{admitted}/{processed}")
            current = None
    except Deadline:
        if verifying:
            status = "error"
            note = "The deadline interrupted independent verification of a candidate."
        else:
            note = "No counterexample was found in the completed prefix before the time limit."
    except Exception as exc:
        status = "error"
        witness = None
        note = f"Search failed ({type(exc).__name__}: {exc})."

    parts = []
    if complete:
        parts.append("Exhaustive orders (n:eligible/all unlabeled classes): "
                     + ", ".join(complete))
    if current is not None:
        parts.append(f"n={current}: first {processed} outputs of graphs({current}) "
                     f"in deterministic parent-then-mask order, {admitted} eligible")
    print(json.dumps({"status": status, "checked": "; ".join(parts),
                      "witness": witness, "note": note}, separators=(",", ":")))


if __name__ == "__main__":
    main()
```
