```python
import time
import json
from itertools import combinations, product

START = time.monotonic()
SEARCH_END = START + 850
VERIFY_END = START + 890
ORDERS = range(26, 31)
LENGTHS = range(1, 8)


class SearchCutoff(Exception):
    pass


def representatives(n, k):
    # Cuts at 2 through n-2 ensure both endpoint parts are at least 2.
    for cuts in combinations(range(2, n - 1), k - 1):
        if time.monotonic() >= SEARCH_END:
            raise SearchCutoff
        ends = (0,) + cuts + (n,)
        a = tuple(y - x for x, y in zip(ends, ends[1:]))
        if a <= a[::-1]:
            yield a


def weights(n):
    # A tree has 4*3**(n-1) proper colorings. Every coefficient is
    # smaller than base, so the digits of P_4(base) ARE its coefficients.
    base = 1 << (4 * 3 ** (n - 1)).bit_length()
    monomials = (1, base, base**2, base**3)
    total = sum(monomials)
    return [()] + [
        tuple(x * (total - x) ** (a - 1) for x in monomials)
        for a in range(1, n + 1)
    ]


def packed(parts, table):
    a, b, c, d = table[parts[0]]
    for size in parts[1:]:
        s = a + b + c + d
        w, x, y, z = table[size]
        a, b, c, d = (s - a) * w, (s - b) * x, (s - c) * y, (s - d) * z
    return a + b + c + d


def build_tree(parts):
    edges = [(i - 1, i) for i in range(1, len(parts))]
    vertex = len(parts)
    for i, size in enumerate(parts):
        for _ in range(size - 1):
            edges.append((i, vertex))
            vertex += 1
    adj = [[] for _ in range(vertex)]
    for u, v in edges:
        adj[u].append(v)
        adj[v].append(u)
    return adj, edges


def tree_code(adj):
    def rooted(v, parent):
        children = sorted(rooted(w, v) for w in adj[v] if w != parent)
        return "(" + "".join(children) + ")"

    return min(rooted(v, -1) for v in range(len(adj)))


def direct_counts(adj):
    # Independently enumerate assignments on the nonleaves of the explicit
    # graph. For each valid assignment, count every choice at each leaf
    # by its actual color sum, without packed arithmetic or a path recurrence.
    core = [v for v, neighbors in enumerate(adj) if len(neighbors) > 1]
    index = {v: i for i, v in enumerate(core)}
    links = [(index[v], index[w]) for v in core for w in adj[v]
             if v < w and w in index]
    parents = [index[neighbors[0]] for neighbors in adj if len(neighbors) == 1]
    counts = [0] * (3 * len(adj) + 1)

    for colors in product(range(4), repeat=len(core)):
        if time.monotonic() >= VERIFY_END:
            raise TimeoutError("independent verification reached its deadline")
        if any(colors[i] == colors[j] for i, j in links):
            continue
        ways = [1]
        for parent in parents:
            extended = [0] * (len(ways) + 3)
            for color in range(4):
                if color != colors[parent]:
                    for j, count in enumerate(ways):
                        extended[j + color] += count
            ways = extended
        offset = sum(colors)
        for j, count in enumerate(ways):
            counts[offset + j] += count
    return counts


def verify(left, right):
    c, c_edges = build_tree(left)
    d, d_edges = build_tree(right)
    if len(c) != len(d) or tree_code(c) == tree_code(d):
        raise ValueError("the candidate failed the independent tree comparison")
    pc, pd = direct_counts(c), direct_counts(d)
    if pc != pd or sum(pc) != 4 * 3 ** (len(c) - 1):
        raise ValueError("the candidate failed the independent coloring count")
    return {"n": len(c), "C_edges": c_edges, "D_edges": d_edges}


def main():
    count = 0
    last = None

    def result(status, note, witness=None):
        checked = (
            f"All distinct same-n pairs among the first {count} representatives "
            "in lexicographic (k,n,a) order: k=1..7, n=26..30, a a positive "
            "k-tuple summing to n with endpoints >=2 and a<=reverse(a), "
            "with a[i]-1 leaves attached at path vertex i"
        )
        if last is not None:
            checked += f"; last inclusive (k,n,a)=({len(last)},{sum(last)},{last})"
        return {"status": status, "checked": checked, "witness": witness, "note": note}

    try:
        tables = {n: weights(n) for n in ORDERS}
        seen = {n: ({}, {}) for n in ORDERS}
        # In this order the batch sizes before reversal filtering,
        # binomial(n-3,k-1), are nondecreasing. Keep each index across k.
        for k in LENGTHS:
            for n in ORDERS:
                first, overflow = seen[n]
                table = tables[n]
                for parts in representatives(n, k):
                    value = packed(parts, table)
                    # Store a short key in the common case. A hash match
                    # always gets a full-vector comparison; unequal vectors
                    # sharing a hash remain searchable by their exact value.
                    old = first.setdefault(hash(value), parts)
                    if old != parts and packed(old, table) != value:
                        old = overflow.setdefault(value, parts)
                    count += 1
                    last = parts
                    if old != parts:
                        witness = verify(old, parts)
                        return result(
                            "counterexample",
                            "Independent coloring counts agree on the two nonisomorphic trees.",
                            witness,
                        )
                if k == LENGTHS[-1]:
                    del seen[n]
        return result("none_found", "The stated range was exhausted without a collision.")
    except SearchCutoff:
        return result("none_found", "The search reached its time cutoff without a collision in the completed prefix.")
    except Exception as exc:
        return result("error", f"Search failed with {type(exc).__name__}: {exc}.")


if __name__ == "__main__":
    print(json.dumps(main(), separators=(",", ":")))
```
