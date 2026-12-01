```python
import time
from math import factorial
import json

DEADLINE = time.monotonic() + 850
MAX_K = 20


def tick():
    if time.monotonic() >= DEADLINE:
        raise TimeoutError


def require(condition, message):
    if not condition:
        raise ValueError(message)


def make_h(k):
    # H is the complement of the circular ladder C_k x K_2.
    # Vertex 2*i+s is on rung i, side s. Rotations and side exchange act
    # transitively. For k=3 the complement is C_6; for k>=4 its minimum
    # degree n-4 is at least n/2, so it is connected.
    edges = set()
    for u in range(2 * k):
        for v in range(u + 1, 2 * k):
            tick()
            d = v // 2 - u // 2
            if d == 0 or (u % 2 == v % 2 and d in (1, k - 1)):
                continue
            edges.add((u, v))
    return edges


def matching_count(n):
    # The last vertex is unmatched or has one of n-1 possible partners.
    a, b = 1, 1
    for t in range(2, n + 1):
        tick()
        a, b = b, b + (t - 1) * a
    return b


def check_packing_certificate(k, edges):
    # Any two omitted matchings extend individually to perfect matchings.
    # Their union then consists of doubled edges and alternating even cycles.
    # Allocate consecutive runs of r rungs to components of order 2r.
    # The rim of each run contains the required cycle (just an edge if r=1).
    # Thus all omissions fit in the complement of H under ONE permutation.
    for a in range(k):
        for b in range(a + 1, k + 1):
            tick()
            rim = list(range(2 * a, 2 * b, 2))
            rim.extend(range(2 * b - 1, 2 * a, -2))
            for i, v in enumerate(rim):
                tick()
                u = rim[i - 1]
                require((min(u, v), max(u, v)) not in edges,
                        "A ladder rim uses an edge of H")


def profiles(n):
    # Independently of the ladder argument, the union of two arbitrary
    # matchings consists of paths (including isolates) and even simple
    # cycles. A shared edge is a two-vertex path. Conversely, alternating
    # edge colors realize every such profile. Stream the component multisets.
    kinds = [(s, True) for s in range(n - n % 2, 3, -2)]
    kinds += [(s, False) for s in range(n, 0, -1)]
    stack = []

    def visit(left, first):
        tick()
        if left == 0:
            yield tuple(stack)
            return
        for i in range(first, len(kinds)):
            tick()
            s, cycle = kinds[i]
            if s <= left:
                stack.append((s, cycle))
                yield from visit(left - s, i)
                stack.pop()

    yield from visit(n, 0)


def intersection_contains_copy(profile, h_adj, h_edges):
    # Build the actual intersection by specifying its missing edges.
    # No ladder coordinates or packing certificate are used in this search.
    n = len(h_adj)
    earlier = [[] for _ in range(n)]
    start = 0
    for size, cycle in profile:
        tick()
        for v in range(start + 1, start + size):
            tick()
            earlier[v].append(v - 1)
        if cycle:
            earlier[start + size - 1].append(start)
        start += size

    to_h = [-1] * n

    def assign(i, unused):
        tick()
        if i == n:
            # Invert the proposed bijection and check the definition directly:
            # every edge of H must be present; extra edges do not matter.
            image = [0] * n
            for v, u in enumerate(to_h):
                image[u] = v
            for u, v in h_edges:
                tick()
                a, b = image[u], image[v]
                if a in earlier[b] or b in earlier[a]:
                    return False
            return True

        choices = unused
        for j in earlier[i]:
            choices &= ~h_adj[to_h[j]]
        while choices:
            tick()
            bit = choices & -choices
            choices ^= bit
            to_h[i] = bit.bit_length() - 1
            if assign(i + 1, unused ^ bit):
                return True
        return False

    return assign(0, (1 << n) - 1)


def independently_verify(w):
    n = w["n"]
    require(n == w["H"]["order"] and n >= 6 and n % 2 == 0,
            "The witness is not in the searched spanning domain")
    adj = [0] * n
    edges = []
    for a, b in w["H"]["edges"]:
        tick()
        u, v = a - 1, b - 1
        require(0 <= u < v < n and not (adj[u] & (1 << v)),
                "H is not a simple graph on the specified vertices")
        adj[u] |= 1 << v
        adj[v] |= 1 << u
        edges.append((u, v))

    seen, pending = 0, 1
    while pending:
        tick()
        bit = pending & -pending
        seen |= bit
        pending = (pending | adj[bit.bit_length() - 1]) & ~seen
    require(seen == (1 << n) - 1, "H is disconnected")

    # A full orbit of vertex 0 suffices: compose one map with another's inverse.
    k = n // 2
    for t in range(n):
        tick()
        p = [2 * ((u // 2 + t // 2) % k) + ((u % 2) ^ (t % 2))
             for u in range(n)]
        require(p[0] == t and len(set(p)) == n, "Invalid orbit permutation")
        for u, v in edges:
            tick()
            require(adj[p[u]] & (1 << p[v]), "Orbit map does not preserve H")

    # Independently count the family by its number j of missing edges:
    # order 2j distinct endpoints, then forget pair order and orientation.
    size = 0
    for j in range(k + 1):
        tick()
        size += factorial(n) // (factorial(n - 2 * j) * (1 << j) * factorial(j))
    m = n * (n - 1) // 2
    require(size == w["family_size"] and
            w["canonical_size"] == 1 << (m - len(edges)) and
            (size << len(edges)) > (1 << m), "The strict density test failed")

    # Strict reading: include a member paired with itself. The family is
    # label-invariant and intersection depends only on the union of omissions,
    # so these are ALL pair intersections up to relabeling, including self-pairs.
    for profile in profiles(n):
        tick()
        require(intersection_contains_copy(profile, adj, edges),
                "A pair intersection contains no copy of H")
        yield None


def main():
    last, candidate, verified = 2, None, 0
    status, witness = "none_found", None
    note = "No counterexample was established in the specified search."

    try:
        # A vertex-transitive H needs only ONE violating n; equality at
        # finitely many n is never used to infer the canonical-density property.
        for k in range(3, MAX_K + 1):
            tick()
            n = 2 * k
            edges = make_h(k)
            size = matching_count(n)
            bound = 1 << (n * (n - 1) // 2 - len(edges))
            last = k
            if size <= bound:
                continue

            candidate = k
            check_packing_certificate(k, edges)
            w = {
                "n": n,
                "H": {"order": n,
                      "edges": [[u + 1, v + 1] for u, v in sorted(edges)]},
                "family": "All graphs on {1,...,n} whose missing edges form a "
                          "matching, including the empty matching.",
                "family_size": size,
                "canonical_size": bound,
            }
            for _ in independently_verify(w):
                verified += 1
                tick()
            witness, status = w, "counterexample"
            note = (f"The {size} members are pairwise H-intersecting, exceeding "
                    f"the canonical bound of {bound} for this vertex-transitive H.")
            break
    except TimeoutError:
        note = "The time limit was reached without an independently verified counterexample."
    except (ValueError, ArithmeticError, RuntimeError) as exc:
        status, note = "error", f"Verification error: {exc}."

    checked = ("No size comparisons completed" if last < 3 else
               f"Compared family sizes for every k from 3 through {last}, in order: "
               "H is the complement of the circular ladder C_k x K_2, "
               "n=|V(H)|=2k, and the family omits an arbitrary matching")
    if candidate is not None:
        checked += (f"; at k={candidate}, independently verified {verified} "
                    "intersection profiles in generator order")
        if witness is not None:
            checked += " (all profiles)"
    print(json.dumps({"status": status, "checked": checked,
                      "witness": witness, "note": note}, separators=(",", ":")))


if __name__ == "__main__":
    main()
```
