```python
import json
import time
from collections import deque

START = time.monotonic()
DEADLINE = START + 870
MAX_M = 24
popcount = getattr(int, "bit_count", lambda x: bin(x).count("1"))


class Deadline(Exception):
    pass


def tick():
    if time.monotonic() >= DEADLINE:
        raise Deadline


# Strict reading: c is existential and unrestricted. No individual finite
# value of avec(D) - 2n/(delta+1), however large, is a counterexample.
#
# Search the suggested rings (r=1), and also rings with r=2 distinct exits
# and distinct entries. Link i goes from b[i] to a[i] in the NEXT copy.
# All entries are in one part and all exits in the other. H must be strong.
# There is no assumption that the two parts have the same size.
#
# Between links i and j a walk pays at least Cij = 1 + d_H(a[i],b[j]),
# counting the latter link. The minimum cycle mean of C is tau. For r<=2
# its only possible minimizers are loops and the two-state cycle. We seek
# (delta+1)*tau > 2*m. The independent verifier proves the all-k implication.
progress = dict(jobs=0, job=None, profiles=0, terminals=0)


def profiles(p, q, d, T):
    # For source a[0], truncate its BFS distance at T on the odd part and
    # T-1 on the even part. Every arc advances at most one layer. If
    # d_H(a[0],b[0]) >= T, all layers are nonempty, layer 0 is a singleton,
    # and layers 1 and T-1 contain all out-neighbors of a[0] and all
    # in-neighbors of b[0], respectively.
    s = [1] * (T + 1)
    s[1] = s[T - 1] = d
    even, odd = p - sum(s[::2]), q - sum(s[1::2])

    def fill(i, e, o):
        tick()
        if i == T + 1:
            yield tuple(s)
            return
        left = o if i % 2 else e
        base = s[i]
        for x in range(left if i >= T - 1 else 0, left + 1):
            tick()
            s[i] = base + x
            yield from fill(i + 1, e if i % 2 else e - x,
                            o - x if i % 2 else o)
        s[i] = base

    if min(even, odd) >= 0:
        yield from fill(1, even, odd)


def placements(s, r):
    T = len(s) - 1
    if r == 1:
        yield (0,), (T,)
        return
    for i in range(2, T, 2):
        for j in range(1, T + 1, 2):
            tick()
            if j != T or s[T] >= 2:
                yield (0, i), (T, j)


def cut_possible(s, entries, exits, d):
    # Net forward flow across prefix [0,i] equals its surplus of entries
    # over exits. Every forward arc across it goes from i to i+1. Strong
    # connectivity requires at least one backward arc across each cut.
    flux = []
    net = 0
    for i in range(len(s) - 1):
        tick()
        net += entries.count(i) - exits.count(i)
        flux.append(net)
        if s[i] * s[i + 1] <= net:
            return False

    for i in range(1, len(s) - 1):
        tick()
        cap = s[i] * (s[i - 1] + s[i + 1])
        # Outgoing backward arcs cross cut i-1; incoming backward arcs
        # cross cut i. Internal degrees omit the respective linking arcs.
        if d * s[i] - exits.count(i) > cap - flux[i - 1]:
            return False
        if d * s[i] - entries.count(i) > cap - flux[i]:
            return False
    return True


def distances(mask, m, source):
    unseen = (1 << m) - 1
    front = 1 << source
    unseen ^= front
    result = [-1] * m
    depth = 0
    while front:
        tick()
        following = 0
        while front:
            tick()
            bit = front & -front
            front ^= bit
            u = bit.bit_length() - 1
            result[u] = depth
            following |= (mask >> (u * m)) & unseen
        front = following
        unseen ^= front
        depth += 1
    return result


def verify(parts, arcs, links, expected_d, twice_tau):
    # Fresh adjacency sets and ordinary queue BFS, independent of the bit
    # graph, layer pruning, degree propagation, and cycle-mean calculation.
    global DEADLINE
    DEADLINE = START + 885
    m = sum(map(len, parts))

    def require(ok, message):
        if not ok:
            raise ValueError("verification: " + message)

    require(sorted(parts[0] + parts[1]) == list(range(m)), "bad partition")
    side = set(parts[0])
    require(len(links) in (1, 2), "bad link count")
    require(len({u for u, v in links}) == len(links) ==
            len({v for u, v in links}), "marks not distinct")
    require(all(b not in side and a in side for b, a in links), "bad marks")

    def build(k, with_links):
        n = k * m
        g = [set() for _ in range(n)]
        indeg = [0] * n

        def add(u, v):
            require(0 <= u < n and 0 <= v < n and u != v, "invalid arc")
            require((u % m in side) != (v % m in side), "not bipartite")
            require(v not in g[u], "duplicate arc")
            g[u].add(v)
            indeg[v] += 1

        for i in range(k):
            tick()
            for u, v in arcs:
                tick()
                require(0 <= u < m and 0 <= v < m, "nonlocal internal arc")
                add(i * m + u, i * m + v)
            if with_links:
                for b, a in links:
                    tick()
                    require(0 <= b < m and 0 <= a < m, "nonlocal mark")
                    add(i * m + b, ((i + 1) % k) * m + a)
        return g, indeg

    def bfs(g, source):
        ds = [-1] * len(g)
        ds[source] = 0
        queue = deque([source])
        while queue:
            tick()
            u = queue.popleft()
            for v in g[u]:
                tick()
                if ds[v] < 0:
                    ds[v] = ds[u] + 1
                    queue.append(v)
        require(-1 not in ds, "not strongly connected")
        return ds

    H, _ = build(1, False)
    hd = []
    for v in range(m):
        tick()
        hd.append(bfs(H, v))
    ring, indeg = build(2, True)
    require(indeg == list(map(len, ring)), "not balanced")
    d = min(indeg)
    require(d == expected_d and d >= 3, "wrong minimum degree")
    ecc_sum = 0
    for v in range(2 * m):
        tick()
        ecc_sum += max(bfs(ring, v))

    # Certify each transition inequality by a potential, not by using the
    # search's cycle formula. All arithmetic here is in half-arc units.
    r = len(links)
    w = [[2 * (1 + hd[a][b]) - twice_tau for b, _ in links]
         for _, a in links]
    h = [0] * r
    for _ in range(r - 1):
        tick()
        h = [min([h[j]] + [h[i] + w[i][j] for i in range(r)])
             for j in range(r)]
    require(all(w[i][j] >= h[j] - h[i] for i in range(r) for j in range(r)),
            "transition inequality failed")
    require(twice_tau * (d + 1) > 4 * m, "slope not strictly refuting")

    # For EVERY k>=2 the degree neighborhoods are the same as for k=2;
    # copies are disjoint, and the strong blocks are linked in a cycle.
    # From ANY vertex, a path to the preceding copy uses s>=k-1 links.
    # Summing the verified inequalities over its s-1 transitions gives
    # 2*length >= (k-2)*twice_tau + min(h)-max(h). This bounds every
    # eccentricity below, hence also their average. Since n=k*m, the
    # strict slope check makes the gap unbounded, independently of c.
    return dict(parts=parts, internal_arcs=arcs, arcs_to_next_copy=links,
                copies="every integer k >= 2, copy indices modulo k",
                delta=d, twice_tau=twice_tau, potential=h,
                avec_at_k2=[ecc_sum, 2 * m])


def search_profile(s, el, xl, d):
    m = sum(s)
    r = len(el)
    level = []
    start = []
    for i, size in enumerate(s):
        tick()
        start.append(len(level))
        level.extend([i] * size)
    # Within each layer, place the marks first, without loss of generality
    # under relabeling. Ordinary vertices need not have distinct degrees.
    a = [start[i] + el[:j].count(i) for j, i in enumerate(el)]
    b = [start[i] + xl[:j].count(i) for j, i in enumerate(xl)]
    possible = 0
    rows = [0] * m
    cols = [0] * m
    for u in range(m):
        for v in range(m):
            tick()
            if ((level[u] - level[v]) % 2 and level[v] <= level[u] + 1
                    and (u, v) not in zip(a, b)):
                bit = 1 << (u * m + v)
                possible |= bit
                rows[u] |= bit
                cols[v] |= bit

    def reject():
        progress["terminals"] += 1
        return None

    def visit(fixed, allowed):
        while True:
            tick()
            before = fixed, allowed
            min_lower = m + 1
            for v in range(m):
                tick()
                masks = rows[v], cols[v]
                extras = int(v in b), int(v in a)
                low = [popcount(fixed & mask) + x
                       for mask, x in zip(masks, extras)]
                high = [popcount(allowed & mask) + x
                        for mask, x in zip(masks, extras)]
                lo, hi = max(d, *low), min(high)
                if lo > hi:
                    return reject()
                min_lower = min(min_lower, lo)
                for j, mask in enumerate(masks):
                    if low[j] == hi:
                        allowed &= ~(mask & ~fixed)
                    elif high[j] == lo:
                        fixed |= allowed & mask
            if min_lower > d:
                return reject()
            if before == (fixed, allowed):
                break

        ds = [distances(fixed, m, u) for u in a]
        bounds = [2 * (1 + ds[i][b[i]]) for i in range(r)
                  if ds[i][b[i]] >= 0]
        if r == 2 and ds[0][b[1]] >= 0 and ds[1][b[0]] >= 0:
            bounds.append(2 + ds[0][b[1]] + ds[1][b[0]])
        # Additional arcs can only shorten paths already present.
        if bounds and min(bounds) * (d + 1) <= 4 * m:
            return reject()

        free = allowed ^ fixed
        if free:
            bit = free & -free
            answer = visit(fixed, allowed ^ bit)
            if answer is not None:
                return answer
            return visit(fixed | bit, allowed)

        for u in range(m):
            tick()
            if -1 in distances(fixed, m, u):
                return reject()
        arcs = []
        for u in range(m):
            for v in range(m):
                tick()
                if fixed & (1 << (m * u + v)):
                    arcs.append([u, v])
        parts = [[v for v in range(m) if level[v] % 2 == i] for i in (0, 1)]
        return verify(parts, arcs, list(zip(b, a)), d, min(bounds))

    return visit(0, possible)


def search():
    for m in range(6, MAX_M + 1):
        tick()
        # Smaller blocks, then fewer possible arcs, then denser degree
        # constraints first within each marked family.
        for p in sorted(range(3, m - 2), key=lambda x: (x * (m - x), x)):
            q = m - p
            for r in (1, 2):
                for d in range(min(p, q), 2, -1):
                    tick()
                    progress.update(job=(p, q, r, d), profiles=0, terminals=0)
                    # Both diagonal transitions must individually beat the
                    # threshold. T is the least odd distance that does so.
                    T = 2 * (m // (d + 1)) + 1
                    for s in profiles(p, q, d, T):
                        for el, xl in placements(s, r):
                            tick()
                            if cut_possible(s, el, xl, d):
                                ans = search_profile(s, el, xl, d)
                                if ans is not None:
                                    return ans
                            progress["profiles"] += 1
                            progress["terminals"] = 0
                    progress["jobs"] += 1
                    progress.update(job=None, profiles=0, terminals=0)
    return None


# In particular the single-link isomorphism classes need not be explicitly
# generated: flux is 1 on every cut. The outgoing cut test forces
# s[i-1]+s[i+1] >= d+1 at every interior layer. Summing and using
# s[0]+s[T]+s[1]+s[T-1] >= 2*d+2 contradicts (T+1)*(d+1)>2*m.
# The same computational cut test handles two links without assuming that
# their flux is constant. Graph DFS uses polynomial space and no catalogue.
def main():
    witness = None
    try:
        witness = search()
        if witness is None:
            status = "none_found"
            note = "The bounded block-family search finished without refuting the conjecture."
        else:
            status = "counterexample"
            note = "The verified transition potential forces the gap to grow linearly in the number of copies."
    except Deadline:
        status = "none_found"
        note = "The time cutoff was reached without a verified refuting family."
    except Exception as exc:
        status = "error"
        note = "Search or verification failed: {}: {}.".format(type(exc).__name__, exc)

    checked = (
        "First {} complete (p,q,r,delta) jobs with p,q>=3, m=p+q<={}, "
        "r in {1,2}, 3<=delta<=min(p,q), ordered by (m,p*q,p,r,-delta); "
        "strong internal blocks, r distinct B-to-next-A links with distinct "
        "tails and heads, testing the strict minimum-transition-cycle-mean slope"
    ).format(progress["jobs"], MAX_M)
    if progress["job"] is not None:
        checked += (
            "; in job {}, first {} complete layer-size/mark profiles and "
            "{} rejected DFS terminals of the next profile in script order"
        ).format(progress["job"], progress["profiles"], progress["terminals"])
    print(json.dumps(dict(status=status, checked=checked, witness=witness, note=note)))


if __name__ == "__main__":
    main()
```
