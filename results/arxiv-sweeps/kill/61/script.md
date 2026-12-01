```python
from time import monotonic

DEADLINE = monotonic() + 880
import json
from functools import lru_cache
from itertools import combinations


class TimeUp(Exception):
    pass


def tick():
    if monotonic() >= DEADLINE:
        raise TimeUp


def vertices(mask):
    while mask:  # At most 16 iterations.
        b = mask & -mask
        yield b.bit_length() - 1
        mask ^= b


def rooted_key(g, v, parent):
    return tuple(sorted(rooted_key(g, w, v) for w in vertices(g[v])
                        if w != parent))


def trees(n):
    # Beyer-He​​detniemi successor for rooted, unlabeled tree level sequences.
    # Retain centroid roots. With two centroids, compare the rooted halves;
    # if they tie, the two rootings already represent the same rooted tree.
    level = list(range(n))
    while True:
        tick()
        start, half = 1, None
        for end in range(2, n + 1):
            if end == n or level[end] == 1:
                size = end - start
                if 2 * size > n:
                    break
                if 2 * size == n:
                    half = start
                start = end
        else:
            g, last = [0] * n, [0] * n
            for v in range(1, n):
                h = level[v]
                p = last[h - 1]
                g[p] |= 1 << v
                g[v] |= 1 << p
                last[h] = v
            if half is None or rooted_key(g, 0, half) <= rooted_key(g, half, 0):
                yield tuple(g)

        p = n - 1
        while p and level[p] <= 1:
            p -= 1
        if not p:
            return
        q = p - 1
        while level[q] != level[p] - 1:
            q -= 1
        for i in range(p, n):
            level[i] = level[i - (p - q)]


class Matchings:
    # Digit k counts k-edge matchings. Even the total number of edge subsets
    # is below the digit base, so ordinary multiplication works for disjoint
    # unions without carries.
    def __init__(self, g):
        self.g = g
        self.width = len(g) + 1
        self.memo = {}

    def get(self, mask):
        if not mask:
            return 1
        val = self.memo.get(mask)
        if val is not None:
            return val
        tick()
        b = mask & -mask
        rest = mask ^ b
        adjacent = self.g[b.bit_length() - 1] & rest
        used = sum(self.get(rest ^ (1 << w)) for w in vertices(adjacent))
        val = self.get(rest) + (used << self.width)
        if len(self.memo) >= 512:
            self.memo.clear()
        self.memo[mask] = val
        return val


@lru_cache(maxsize=4096)
def radius_bin(n, packed, k):
    # floor(2**k * lambda**2). For a forest the adjacency characteristic
    # polynomial has coefficient (-1)**j * m_j at degree n-2j: only fixed
    # points and disjoint edge transpositions contribute to the determinant.
    # Thus it is x**(n%2) * Q(x*x), with Q monic and real-rooted.
    tick()
    d, w = n // 2, n + 1
    digit = (1 << w) - 1
    c = []
    for j in range(d + 1):
        a = ((packed >> (w * j)) & digit) << (k * j)
        c.append(-a if j % 2 else a)

    # These are 2**(k*d) Q(x/2**k) and its nonconstant derivatives.
    rows = []
    while len(c) > 1:
        rows.append(c)
        degree = len(c) - 1
        c = [(degree - i) * c[i] for i in range(degree)]

    if k == 8:
        # Bipartite symmetry and trace(A**2) give lambda**2 <= n-1.
        lo, hi = 0, n << k
    else:
        h = k // 2
        lo = radius_bin(n, packed, h) << h
        hi = lo + (1 << h)

    while hi - lo > 1:
        tick()
        x = (lo + hi) // 2
        # A point is strictly above every root iff all Taylor coefficients
        # there are positive (all roots are real and the leading term is +).
        for row in rows:
            val = 0
            for a in row:
                val = val * x + a
            if val <= 0:
                lo = x
                break
        else:
            hi = x
    return lo


def at_least(n, new, old):
    if new == old:
        return True
    # The monic square-free part of Q_new * Q_old has integer discriminant
    # >= 1 in absolute value, degree <= n, and all roots in [0,n]. Bounding
    # all but one factor in its discriminant gives a distinct-root gap of
    # at least n**(-(binom(n,2)-1)). This also decides non-cospectral ties.
    limit = n.bit_length() * (n * (n - 1) // 2)
    k = 8
    while True:
        tick()
        a, b = radius_bin(n, new, k), radius_bin(n, old, k)
        if a != b:
            return a > b
        if k >= limit:
            return True
        k *= 2


@lru_cache(maxsize=512)
def sustainable(g):
    tick()
    n = len(g)
    full = (1 << n) - 1
    m = Matchings(g)
    original = m.get(full)
    parent, order = [-1] * n, [0]
    for v in order:
        for w in vertices(g[v]):
            if w != parent[v]:
                parent[w] = v
                order.append(w)
    side = [1 << i for i in range(n)]
    for v in reversed(order[1:]):
        side[parent[v]] |= side[v]

    def edge_ok(v):
        tick()
        u = parent[v]
        a, b = side[v], full ^ side[v]
        base = m.get(a) * m.get(b)
        right = [(j, m.get(b ^ (1 << j))) for j in vertices(b)]
        for i in vertices(a):
            left = m.get(a ^ (1 << i)) << m.width
            for j, r in right:
                tick()
                # Strictly nonadjacent in the ORIGINAL tree: the deleted
                # edge is forbidden. Every other cross pair is a nonedge.
                if (i, j) == (v, u):
                    continue
                # Matchings either omit the new bridge or use it and omit
                # both endpoints in the component matchings.
                if at_least(n, base + left * r, original):
                    return True
        return False

    priority = lambda v: g[v].bit_count() * g[parent[v]].bit_count()
    return all(edge_ok(v) for v in sorted(order[1:], key=priority, reverse=True))


def predecessors(g):
    # If the donor had no off-path edges the shift did nothing. If the
    # receiver had none, reversing the bare path gives an isomorphism.
    # Otherwise the shift increases the number of leaves by exactly one.
    # In the result the donor is a leaf; the receiver is the first branch
    # along its stem. Undo every nonempty proper subset of the merged edges.
    for v, neighbors in enumerate(g):
        tick()
        if neighbors.bit_count() != 1:
            continue
        prev, u = v, neighbors.bit_length() - 1
        while g[u].bit_count() == 2:
            prev, u = u, (g[u] ^ (1 << prev)).bit_length() - 1
        branches = g[u] ^ (1 << prev)
        s = (branches - 1) & branches
        while s:
            tick()
            h = list(g)
            h[u] ^= s
            h[v] |= s
            for x in vertices(s):
                h[x] ^= (1 << v) | (1 << u)
            yield tuple(h)
            s = (s - 1) & branches


# Independent verifier: ordinary edge sets, literal rewiring, and rational
# positive-definiteness tests on the adjacency matrix. It uses neither the
# matching polynomials nor the primary predecessor generator.
def edge(a, b):
    return (a, b) if a < b else (b, a)


def orient(n, edges, root=0):
    if len(edges) != n - 1:
        return None
    adj = [[] for _ in range(n)]
    for a, b in edges:
        if not 0 <= a < b < n:
            return None
        adj[a].append(b)
        adj[b].append(a)
    par, order = [-2] * n, [root]
    par[root] = -1
    for v in order:
        for w in adj[v]:
            if par[w] == -2:
                par[w] = v
                order.append(w)
    return (adj, par, order) if len(order) == n else None


def pd_det(tree, t, s):
    # det(tI-sA) if positive definite, zero otherwise. Eliminate leaves
    # first. The effective diagonal at v is num[v]/den[v], and num[v]
    # is the determinant on the subtree. A nonpositive pivot rules out PD.
    _, par, order = tree
    n = len(order)
    num, den = [t] * n, [1] * n
    ss = s * s
    for v in reversed(order):
        if num[v] <= 0:
            return 0
        u = par[v]
        if u != -1:
            num[u] = num[u] * num[v] - ss * den[v] * den[u]
            den[u] *= num[v]
    return num[order[0]]


def direct_ge(n, new, old, big, old_det):
    # All characteristic coefficients have magnitude <= (1+n)**n by the
    # eigenvalue bound |lambda_i| < n. Evaluation at big is injective:
    # the lowest nonzero difference coefficient cannot be divisible by big.
    if pd_det(new, big, 1) == old_det:
        return True
    lo, hi, den = 0, n, 1
    # Here we separate the actual adjacency eigenvalues, not their squares.
    # The joint square-free polynomial has degree <= 2n, span <= 2n.
    # After this many halvings the common interval is narrower than any
    # distinct-root gap, by the integer discriminant argument.
    d = 2 * n
    steps = d.bit_length() * (d * (d - 1) // 2 + 2)
    for _ in range(steps):
        tick()
        mid = lo + hi
        den *= 2
        above_new = pd_det(new, mid, den) > 0
        above_old = pd_det(old, mid, den) > 0
        if above_new != above_old:
            return above_old
        if above_old:
            lo, hi = 2 * lo, mid
        else:
            lo, hi = mid, 2 * hi
    return True


def literal_sustainable(n, edges, tree):
    big = 2 * (1 + n) ** n + 1
    old_det = pd_det(tree, big, 1)
    for e in sorted(edges):
        tick()
        cut = edges - {e}
        for f in combinations(range(n), 2):
            tick()
            if f in edges:
                continue
            other = orient(n, cut | {f})
            if other is not None and direct_ge(n, other, tree, big, old_det):
                break
        else:
            return False
    return True


def verify(n, edges):
    target = orient(n, edges)
    if target is None or max(map(len, target[0])) <= 2:
        raise ValueError("the proposed obstruction is not a nonpath tree")
    if not literal_sustainable(n, edges, target):
        raise ValueError("direct verification rejected target sustainability")

    # Label the result of a hypothetical last nonisomorphic shift as the
    # target. Its moved edges must be some subset of the receiver's current
    # edges. Guess that subset without assuming stem eligibility, reconstruct
    # the prior graph, then replay the FORWARD definition on its unique path.
    adj = target[0]
    incoming = 0
    for v in range(n):
        if len(adj[v]) != 1:
            continue
        for u in range(n):
            tick()
            if len(adj[u]) < 3:
                continue
            movable = [x for x in adj[u] if x != v]
            # Leave at least two edges at the receiver in the prior tree.
            for k in range(1, len(adj[u]) - 1):
                for moved in combinations(movable, k):
                    tick()
                    prior = ((edges - {edge(u, x) for x in moved})
                             | {edge(v, x) for x in moved})
                    h = orient(n, prior, root=v)
                    if h is None:
                        continue
                    neighbors, par, _ = h
                    x = u
                    while par[x] != v and len(neighbors[par[x]]) == 2:
                        x = par[x]
                    if par[x] != v:
                        continue
                    off = [y for y in neighbors[v] if y != x]
                    replay = ((prior - {edge(v, y) for y in off})
                              | {edge(u, y) for y in off})
                    if replay == edges:
                        incoming += 1
                        if literal_sustainable(n, prior, h):
                            raise ValueError("direct replay found a sustainable predecessor")
    return incoming


def main():
    counts = (1, 1, 1, 2, 3, 6, 11, 23, 47, 106, 235, 551, 1301,
              3159, 7741, 19320)
    done, current, prefix = 0, None, 0
    verifying = False

    def result(status, witness, note):
        checked = (f"All unlabeled trees at orders 1 through {done}"
                   if done else "No complete orders")
        if current is not None:
            checked += (f"; first {prefix} unlabeled trees at n={current} in "
                        "descending centroid-rooted level-sequence order")
        checked += "; tested for a sustainable nonpath with no strict sustainable predecessor"
        return dict(status=status, checked=checked, witness=witness, note=note)

    try:
        # The local obstruction test is equivalent to the full conjecture at
        # each order. If an unreachable sustainable tree exists, choose one
        # with fewest leaves. It is not a path (zero steps are allowed), and
        # cannot have a sustainable strict predecessor: that predecessor has
        # fewer leaves and would be reachable. Conversely a local obstruction
        # cannot be reached, even allowing isomorphic steps. This avoids
        # materializing a reachability catalogue or assuming monotonicity.
        for n, expected in enumerate(counts, 1):
            current, prefix = n, 0
            for g in trees(n):
                tick()
                if (sustainable(g) and max(x.bit_count() for x in g) > 2
                        and not any(sustainable(h) for h in predecessors(g))):
                    verifying = True
                    edges = frozenset((i, j) for i in range(n)
                                      for j in vertices(g[i]) if i < j)
                    incoming = verify(n, edges)
                    prefix += 1
                    return result("counterexample", {
                        "n": n, "edges": sorted(edges),
                        "strict_incoming_labelled_shifts_verified_unsustainable": incoming
                    }, "The verified sustainable nonpath has no nonisomorphic sustainable predecessor.")
                prefix += 1
            if prefix != expected:
                raise ValueError(f"tree count mismatch at order {n}")
            done, current = n, None
        return result("none_found", None,
                      "Every sustainable tree through order 16 is reachable.")
    except TimeUp:
        note = ("Time expired during independent verification, so no witness is reported."
                if verifying else "The wall-time budget expired without a verified obstruction.")
        return result("none_found", None, note)
    except Exception as exc:
        return result("error", None, f"The search stopped on {type(exc).__name__}: {exc}.")


if __name__ == "__main__":
    print(json.dumps(main(), separators=(",", ":")))
```
