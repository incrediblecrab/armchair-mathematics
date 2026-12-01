```python
import json
import time
from itertools import combinations, permutations

DEADLINE = time.monotonic() + 870
FULL_GROUP = "all permutations of the listed vertices"


def check_time():
    if time.monotonic() >= DEADLINE:
        raise TimeoutError


def timed(items):
    for item in items:
        check_time()
        yield item


def orbit_covers(n):
    # On undirected K_n, Sym(V) sends any Hamilton cycle to any other:
    # map the vertices of one cyclic listing to the corresponding vertices
    # of the other. The only nonempty union of orbits is thus the full orbit.
    uses = dict.fromkeys(combinations(range(n), 2), 0)
    for tail in timed(permutations(range(1, n))):
        # Starting at 0 removes rotations; this comparison removes reversal.
        if tail[0] < tail[-1]:
            u = 0
            for v in tail + (0,):
                uses[(u, v) if u < v else (v, u)] += 1
                u = v
    return all(count == 1 for count in uses.values())


def make_witness(n):
    return {
        "directed": False,
        "vertices": list(range(n)),
        "edges": [list(e) for e in combinations(range(n), 2)],
        "H": FULL_GROUP,
    }


def verify_negative(w):
    # Independent of the orbit argument: enumerate actual edge partitions
    # and look for a violating permutation for each one.
    vertices = tuple(w["vertices"])
    if (w["directed"] is not False or w["H"] != FULL_GROUP
            or len(vertices) not in (3, 5, 7)
            or vertices != tuple(range(len(vertices)))):
        raise ValueError("The witness does not describe a supported graph-group pair.")

    edges = frozenset(tuple(e) for e in w["edges"])
    complete = {(a, b) for a in vertices for b in vertices if a < b}
    if edges != complete or len(edges) != len(w["edges"]):
        raise ValueError("The witness is not a simple complete graph.")
    # Completeness proves both regularity and that every permutation is an
    # automorphism, without assuming these properties of an arbitrary input.

    def edge(a, b):
        return (min(a, b), max(a, b))

    def partitions(left):
        check_time()
        if not left:
            yield ()
            return

        # Exactly one part must own the least remaining edge. Starting that
        # cycle with a -> b fixes its rotation and orientation uniquely.
        a, b = min(left)
        rest = tuple(v for v in vertices if v != a and v != b)
        for tail in timed(permutations(rest)):
            walk = (a, b) + tail
            cycle = frozenset(edge(walk[i - 1], v) for i, v in enumerate(walk))
            if cycle <= left:
                for suffix in timed(partitions(left - cycle)):
                    yield (cycle,) + suffix

    def invariant(partition):
        for p in timed(permutations(vertices)):
            for cycle in partition:
                image = frozenset(edge(p[a], p[b]) for a, b in cycle)
                if image not in partition:
                    return False
        return True

    count = 0
    for partition in timed(partitions(edges)):
        count += 1
        if invariant(partition):
            raise ValueError("Direct verification found an invariant Hamilton decomposition.")
    return count


def main():
    # Strictly, “determine whether” poses a decision problem. As requested,
    # “counterexample” denotes a NO instance, not a refutation of that problem.
    completed = []
    status, witness = "none_found", None
    note = "Every completed case admits an invariant Hamilton decomposition."
    try:
        # Undirected complete graphs, not the reported tournament examples.
        for n in timed((3, 5, 7)):
            if orbit_covers(n):
                completed.append(n)
                continue
            candidate = make_witness(n)
            count = verify_negative(candidate)
            completed.append(n)
            status, witness = "counterexample", candidate
            note = (f"All {count} Hamilton decompositions fail H-invariance, "
                    "which refutes blanket existence but not the decision problem.")
            break
    except TimeoutError:
        note = "The wall-time cutoff was reached; unfinished cases are excluded."
    except ValueError as exc:
        status, witness, note = "error", None, str(exc)

    print(json.dumps({
        "status": status,
        "checked": f"Completed simple undirected K_n with H = Sym(V) for n in {completed}.",
        "witness": witness,
        "note": note,
    }))


if __name__ == "__main__":
    main()
```
