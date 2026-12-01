```python
import sys
import time

START = time.monotonic()
sys.dont_write_bytecode = True

import json
from array import array
from collections import deque
from itertools import combinations, permutations

LAST_N = 9  # One order beyond the suggested exhaustive test.
MAX_COMPLEMENT_DEGREE = LAST_N // 2 - 1
SEARCH_END = START + 850
VERIFY_END = START + 885
popcount = getattr(int, "bit_count", lambda x: bin(x).count("1"))


class TimeLimit(Exception):
    pass


def check_time(limit=SEARCH_END):
    if time.monotonic() >= limit:
        raise TimeLimit


def edge_bit(i, j):
    if i > j:
        i, j = j, i
    return 1 << (j * (j - 1) // 2 + i)


def decode(n, code):
    rows = [0] * n
    for j in range(1, n):
        for i in range(j):
            if code & edge_bit(i, j):
                rows[i] |= 1 << j
                rows[j] |= 1 << i
    return rows


def canonical(rows):
    """Exact isomorphism code by partition refinement and individualization."""
    n = len(rows)

    def visit(cells):
        check_time()
        while True:
            masks = [sum(1 << v for v in cell) for cell in cells]
            refined = []
            for cell in cells:
                if len(cell) == 1:
                    refined.append(cell)
                    continue
                groups = {}
                for v in cell:
                    key = tuple(popcount(rows[v] & m) for m in masks)
                    groups.setdefault(key, []).append(v)
                refined.extend(groups[key] for key in sorted(groups))
            if len(refined) == len(cells):
                break
            cells = refined

        pos = next((i for i, c in enumerate(cells) if len(c) > 1), None)
        if pos is None:
            order = [c[0] for c in cells]
            return sum(
                edge_bit(i, j)
                for j in range(1, n)
                for i in range(j)
                if rows[order[j]] & (1 << order[i])
            )

        cell = cells[pos]
        tried = []
        best = None
        for v in cell:
            # Swapping twins in the same cell preserves the colored graph.
            if any(((rows[v] ^ rows[w]) & ~((1 << v) | (1 << w))) == 0
                   for w in tried):
                continue
            tried.append(v)
            split = [[v], [w for w in cell if w != v]]
            value = visit(cells[:pos] + split + cells[pos + 1:])
            if best is None or value < best:
                best = value
        return best

    return visit([list(range(n))])


def next_complements(previous, n):
    # Deleting a vertex preserves the fixed maximum-degree bound. Keep all
    # such parents, not just those satisfying the Dirac bound at order n-1.
    result = set()
    for code in previous:
        check_time()
        base = decode(n - 1, code)
        free = [v for v, row in enumerate(base)
                if popcount(row) < MAX_COMPLEMENT_DEGREE]
        for d in range(min(len(free), MAX_COMPLEMENT_DEGREE) + 1):
            for neighbors in combinations(free, d):
                rows = base + [sum(1 << v for v in neighbors)]
                for v in neighbors:
                    rows[v] |= 1 << (n - 1)
                result.add(canonical(rows))
    return result


def path_table(n):
    """Index all paths of K_n modulo reversal only, and all their backbites."""
    bits = [[edge_bit(i, j) if i != j else 0 for j in range(n)]
            for i in range(n)]
    paths, masks, by_mask = [], [], {}
    for p in permutations(range(n)):
        if p[0] > p[-1]:
            continue
        i = len(paths)
        if i % 2048 == 0:
            check_time()
        mask = sum(bits[a][b] for a, b in zip(p, p[1:]))
        by_mask[mask] = i
        paths.append(p)
        masks.append(mask)

    # A path's undirected edge set determines its ordering up to reversal.
    moves = array("L" if array("I").itemsize < 4 else "I")
    for i, p in enumerate(paths):
        if i % 1024 == 0:
            check_time()
        for r in (p, p[::-1]):
            for k in range(2, n):
                removed = bits[r[k - 1]][r[k]]
                added = bits[r[0]][r[k]]
                moves.append(by_mask[masks[i] ^ removed ^ added])
    return paths, masks, memoryview(moves)


def find_missed(n, complement, table):
    paths, masks, moves = table
    unseen = bytearray()
    for i in range(0, len(masks), 4096):
        check_time()
        unseen.extend((m & complement) == 0 for m in masks[i:i + 4096])

    root = unseen.find(b"\x01")
    if root < 0:
        raise RuntimeError("no Hamiltonian path in a graph meeting the degree bound")
    unseen[root] = 0
    queue = deque([root])
    width = 2 * (n - 2)
    steps = 0
    while queue:
        if steps % 1024 == 0:
            check_time()
        steps += 1
        offset = width * queue.popleft()
        # The added edge is the only new edge, so a K_n move is legal in G
        # exactly when its destination is a path of G.
        for other in moves[offset:offset + width]:
            if unseen[other]:
                unseen[other] = 0
                queue.append(other)

    missed = unseen.find(b"\x01")
    if missed >= 0:
        return paths[root], paths[missed]
    return None


def independently_verify(witness):
    """Use only the reported edge list and paths, not the search tables."""
    check_time(VERIFY_END)
    n = witness["n"]
    adj = [set() for _ in range(n)]
    for a, b in witness["edges"]:
        if not (0 <= a < b < n) or b in adj[a]:
            return False
        adj[a].add(b)
        adj[b].add(a)
    if any(2 * len(neighbors) < n for neighbors in adj):
        return False

    start = tuple(witness["start_path"])
    target = tuple(witness["unreachable_path"])
    vertices = set(range(n))
    for p in (start, target):
        if len(p) != n or set(p) != vertices:
            return False
        if any(b not in adj[a] for a, b in zip(p, p[1:])):
            return False

    # Here orderings are oriented: reversal is an explicit free move, and
    # every other move is the defining prefix reversal from the first end.
    stack = [start]
    seen = {start}
    steps = 0
    while stack:
        if steps % 512 == 0:
            check_time(VERIFY_END)
        steps += 1
        p = stack.pop()
        if p == target:
            return False
        rev = p[::-1]
        if rev not in seen:
            seen.add(rev)
            stack.append(rev)
        for k in range(3, n + 1):
            if p[k - 1] in adj[p[0]]:
                q = p[:k - 1][::-1] + p[k - 1:]
                if q not in seen:
                    seen.add(q)
                    stack.append(q)
    return True


def main():
    counts = {}
    verifying = False

    def report(status, note, witness=None):
        parts = [
            (f"n={n}: all {total}" if done == total
             else f"n={n}: first {done} of {total}")
            for n, (done, total) in sorted(counts.items())
        ]
        checked = (
            "Simple graph isomorphism classes with 2*delta >= n, ordered "
            "within each n by increasing edge count then increasing "
            "canonical complement code: " + "; ".join(parts)
            if parts else "No graph class completed."
        )
        return {"status": status, "checked": checked, "witness": witness,
                "note": note}

    try:
        complements = {0}  # The single one-vertex graph.
        for n in range(2, LAST_N + 1):
            complements = next_complements(complements, n)
            candidates = []
            for code in complements:
                check_time()
                if all(popcount(row) <= n // 2 - 1 for row in decode(n, code)):
                    candidates.append(code)
            candidates.sort(key=lambda code: (-popcount(code), code))
            counts[n] = [0, len(candidates)]
            table = path_table(n)
            for code in candidates:
                missed = find_missed(n, code, table)
                if missed is not None:
                    verifying = True
                    witness = {
                        "n": n,
                        "edges": [[i, j] for j in range(1, n) for i in range(j)
                                  if not (code & edge_bit(i, j))],
                        "start_path": list(missed[0]),
                        "unreachable_path": list(missed[1]),
                    }
                    if not independently_verify(witness):
                        return report("error", "Independent verification rejected the candidate.")
                    counts[n][0] += 1
                    return report(
                        "counterexample",
                        "Independent traversal from the reported start path confirmed that the other path is unreachable.",
                        witness,
                    )
                counts[n][0] += 1
        return report("none_found", f"The exhaustive search finished through n={LAST_N}.")
    except TimeLimit:
        if verifying:
            return report("error", "The verification deadline expired before the candidate was confirmed.")
        return report("none_found", "The search reached its time cutoff and only completed graph classes are counted.")
    except Exception as exc:
        return report("error", f"The search stopped with {type(exc).__name__}: {exc}.")


if __name__ == "__main__":
    print(json.dumps(main(), separators=(",", ":")))
```
