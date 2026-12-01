```python
from time import monotonic

START = monotonic()
deadline = START + 865  # Reserve 30 seconds for independent verification.
import json
from functools import lru_cache
from heapq import merge
from itertools import combinations, combinations_with_replacement, permutations, product
from math import comb, factorial


class TimeUp(Exception):
    pass


def tick():
    if monotonic() >= deadline:
        raise TimeUp


def schedule():
    # Cheapest estimated batches first within the suggested search, then extend
    # to higher-support M=4 twists. Each merged stream is increasing in rank.
    def stream(m, q, k):
        for r in range(k, 2 * q - 1):
            tick()
            cost = comb(r, k) * (factorial(m) - 1) ** k
            cost *= ((1 << m) - 2) ** 3 * (m - 1) ** q
            yield (int(m == 4 and k > 2), cost, m, q, r, k)

    return merge(*(stream(m, q, k) for m in (3, 4) for q in (3, 4)
                   for k in range(1, 2 * q - 1)))


def width_at_most_two(adj):
    # A completed elimination gives a width-two decomposition. Only then skip.
    live = set(range(len(adj)))
    while live:
        tick()
        v = min(live, key=lambda x: (len(adj[x]), x))
        ns = tuple(adj[v])
        if len(ns) > 2:
            return False
        for u in ns:
            adj[u].remove(v)
        if len(ns) == 2:
            x, y = ns
            adj[x].add(y)
            adj[y].add(x)
        live.remove(v)
    return True


def graphs(q, rank):
    # Right columns are nonempty three-bit neighborhoods, sorted up to right
    # relabeling. Choose the least such list under left relabeling as well.
    for cols in combinations_with_replacement(range(1, 8), q):
        tick()
        if sum(bin(c).count("1") for c in cols) != rank + q + 2:
            continue
        # A long induced cycle must use all three left vertices, hence has
        # length six and uses precisely these three two-neighbor columns.
        if all(c in cols for c in (3, 5, 6)):
            continue
        for h in permutations(range(3)):
            renamed = tuple(sorted(sum(1 << h[i] for i in range(3)
                                       if c & (1 << i)) for c in cols))
            if renamed < cols:
                break
        else:
            edges = tuple((i, j) for i in range(3) for j in range(q)
                          if cols[j] & (1 << i))
            parent = list(range(3 + q))
            adj = [set() for _ in parent]
            chords = []

            def root(v):
                while parent[v] != v:
                    v = parent[v]
                return v

            for e, (i, j) in enumerate(edges):
                v = 3 + j
                adj[i].add(v)
                adj[v].add(i)
                x, y = root(i), root(v)
                if x == y:
                    chords.append(e)
                else:
                    parent[x] = y
            if len(edges) - len(chords) != len(parent) - 1:
                continue
            if not width_at_most_two(adj):
                yield cols, edges, tuple(chords)


def twist_reps(m, k):
    # Tree normalization is vertexwise relabeling, preserving Z. The remaining
    # global relabeling conjugates all chord permutations simultaneously.
    identity = tuple(range(m))

    def extend(prefix, has_stabilizer):
        tick()
        if len(prefix) == k:
            yield prefix
            return
        for p in permutations(identity):
            tick()
            if p == identity:
                continue
            minimal, still_symmetric = True, False
            if has_stabilizer:
                for h in permutations(identity):
                    tick()
                    if h == identity or any(h[g[i]] != g[h[i]]
                                            for g in prefix for i in identity):
                        continue
                    conjugate = [0] * m
                    for i in identity:
                        conjugate[h[i]] = h[p[i]]
                    c = tuple(conjugate)
                    if c < p:
                        minimal = False
                        break
                    if c == p:
                        still_symmetric = True
            if minimal:
                yield from extend(prefix + (p,), still_symmetric)

    yield from extend((), True)


def singleton_images(n, edges, alpha):
    # Pack the forbidden labels at right vertex j into bit block j.
    rows = [[0] * n for _ in range(3)]
    for (i, j), p in zip(edges, alpha):
        for x in range(n):
            rows[i][x] |= 1 << (j * n + p[x])
    return rows


def counter(n, q, rows, left):
    mask = (1 << n) - 1

    def images(i):
        for choice in combinations(rows[i], left[i]):
            tick()
            bits = 0
            for b in choice:
                bits |= b
            yield bits

    def signatures():
        for x in images(0):
            for y in images(1):
                xy = x | y
                for z in images(2):
                    forbidden = xy | z
                    yield tuple(n - ((forbidden >> (j * n)) & mask).bit_count()
                                for j in range(q))

    # Group equal availability vectors, not left-set tuples. On overflow
    # discard the partial histogram and stream the full sum for each query.
    hist = {}
    for av in signatures():
        tick()
        if av not in hist and len(hist) == 64:
            hist = None
            break
        hist[av] = hist.get(av, 0) + 1

    def value(right):
        terms = (hist.items() if hist is not None else
                 ((av, 1) for av in signatures()))
        total = 0
        for av, multiplicity in terms:
            tick()
            ways = multiplicity
            for available, size in zip(av, right):
                if size > available:
                    break
                ways *= comb(available, size)
            else:
                total += ways
        return total

    return value


def graph_trials(job, cols, edges, chords):
    _, _, m, q, _, k = job
    identity = (tuple(range(m)),) * len(edges)
    plain_rows = singleton_images(m, edges, identity)
    reserve_rows = singleton_images(m - 2, edges, (tuple(range(m - 2)),) * len(edges))

    @lru_cache(maxsize=32)
    def base(left):
        return (counter(m, q, plain_rows, left),
                counter(m - 2, q, reserve_rows, tuple(x - 1 for x in left)))

    @lru_cache(maxsize=128)
    def untwisted(left, right):
        plain, reserve = base(left)
        return plain(right), reserve(tuple(x - 1 for x in right))

    for support in combinations(range(len(chords)), k):
        tick()
        for maps in twist_reps(m, k):
            tick()
            alpha = list(identity)
            for s, p in zip(support, maps):
                alpha[chords[s]] = p
            # Strict reading: nonidentity on at least one simple cycle, not
            # necessarily induced or fixed-point-free. Each supported chord
            # closes a simple fundamental cycle whose tree maps are identity.
            rows = singleton_images(m, edges, alpha)
            tag = (job, cols, support, maps, edges, alpha)
            # Every vertex has a neighbor of positive size, so a_v < M.
            for left in product(range(1, m), repeat=3):
                tick()
                bounds = tuple(m - max(left[i] for i in range(3) if c & (1 << i))
                               for c in cols)
                twisted = counter(m, q, rows, left)
                for right in product(*(range(1, b + 1) for b in bounds)):
                    tick()
                    p, r = untwisted(left, right)
                    yield tag, left, right, p, twisted(right), r


def trials():
    for job in schedule():
        tick()
        _, _, _, q, rank, _ = job
        for cols, edges, chords in graphs(q, rank):
            tick()
            yield from graph_trials(job, cols, edges, chords)


def make_witness(tag, left, right, p, z, r):
    job, _, _, _, edges, alpha = tag
    return {
        "M": job[2], "n_left": 3, "n_right": job[3], "a": list(left + right),
        "edges_left_to_right": [
            [i + 1, j + 4, [x + 1 for x in perm]]
            for (i, j), perm in zip(edges, alpha)
        ],
        "P": p, "Z": z, "R": r,
    }


def verify(w):
    # Rebuild only from the public 1-based witness. No tree, bit masks,
    # histogram, symmetry reduction, or right-side counting formula is reused.
    def require(ok, message):
        if not ok:
            raise ValueError(message)

    m, l, q = w["M"], w["n_left"], w["n_right"]
    a = w["a"]
    require(type(m) is int and m >= 2 and l > 0 and q > 0, "invalid dimensions")
    require(len(a) == l + q and all(type(x) is int and 1 <= x <= m for x in a),
            "invalid profile")
    ids = tuple(range(1, m + 1))
    adj = {v: {} for v in range(1, l + q + 1)}
    for u, v, p in w["edges_left_to_right"]:
        tick()
        require(1 <= u <= l < v <= l + q and v not in adj[u], "invalid edge")
        require(tuple(sorted(p)) == ids, "invalid permutation")
        require(a[u - 1] + a[v - 1] <= m, "infeasible edge")
        adj[u][v] = tuple(p)
        adj[v][u] = tuple(p.index(x) + 1 for x in ids)

    seen, todo = {1}, [1]
    while todo:
        tick()
        for u in adj[todo.pop()]:
            if u not in seen:
                seen.add(u)
                todo.append(u)
    require(len(seen) == len(adj), "disconnected graph")

    nonflat = False

    def cycles(path, transport):
        nonlocal nonflat
        tick()
        for v, perm in adj[path[-1]].items():
            if v == path[0] and len(path) >= 3:
                if len(path) >= 6:
                    require(any(sum(y in adj[x] for y in path) != 2 for x in path),
                            "induced cycle of length at least six")
                if tuple(perm[t - 1] for t in transport) != ids:
                    nonflat = True
            elif v > path[0] and v not in path:
                cycles(path + (v,), tuple(perm[t - 1] for t in transport))

    for v in adj:
        tick()
        cycles((v,), ids)
    require(nonflat, "all cycle composites are identity")

    order = sorted(adj, key=lambda v: (-len(adj[v]), v))

    def direct(n, sizes, twisted):
        chosen = {}

        def visit(i):
            tick()
            if i == len(order):
                return 1
            v = order[i]
            total = 0
            for subset in combinations(range(1, n + 1), sizes[v - 1]):
                tick()
                for u, perm in adj[v].items():
                    if u in chosen and any((perm[x - 1] if twisted else x) in chosen[u]
                                           for x in subset):
                        break
                else:
                    chosen[v] = subset
                    total += visit(i + 1)
                    del chosen[v]
            return total

        return visit(0)

    p = direct(m, a, False)
    z = direct(m, a, True)
    r = direct(m - 2, [x - 1 for x in a], False)
    require((p, z, r) == (w["P"], w["Z"], w["R"]), "independent counts disagree")
    require(p - z < 2 * r, "strict refutation did not verify")


def main():
    global deadline
    count, last = 0, None
    witness, verifying = None, False
    status = "none_found"
    try:
        for tag, left, right, p, z, r in trials():
            tick()
            job, cols, support, maps, _, _ = tag
            count += 1
            last = (job, cols, support, maps, left, right)
            if p - z < 2 * r:
                verifying = True
                deadline = START + 895
                candidate = make_witness(tag, left, right, p, z, r)
                verify(candidate)
                witness, status = candidate, "counterexample"
                note = "Independent enumeration verifies every hypothesis and P-Z < 2R."
                break
        else:
            note = "The entire specified search range was exhausted without a counterexample."
    except TimeUp:
        if verifying:
            status = "error"
            note = "A candidate could not be independently verified before the deadline."
        else:
            note = "The search cutoff was reached without finding a counterexample in the completed prefix."
    except Exception as exc:
        status, witness = "error", None
        note = f"Computation failed with {type(exc).__name__}: {exc}."

    checked = (
        f"First {count} completed representatives of connected chordal bipartite "
        "3-by-q graphs of treewidth >2, q=3,4 and M=3,4, with all positive feasible "
        "profiles and nonempty twist supports. Jobs ascend lexicographically by "
        "J=(int(M=4 and k>2), C(r,k)*(M!-1)^k*(2^M-2)^3*(M-1)^q, M,q,r,k), "
        "r=cycle rank and k=support size. Within J the order is lexicographic by "
        "(least sorted right-neighborhood bitmasks under left relabeling, support "
        "indices among non-tree edges, least simultaneously conjugate permutation "
        "tuple, left sizes, right sizes). The tree greedily accepts lexicographic "
        "left-right edges without closing a cycle. Last inclusive "
        "(J,columns,zero-based support,zero-based images,left sizes,right sizes)="
        + json.dumps(last, separators=(",", ":"))
    )
    print(json.dumps({"status": status, "checked": checked, "witness": witness,
                      "note": note}, separators=(",", ":")))


if __name__ == "__main__":
    main()
```
