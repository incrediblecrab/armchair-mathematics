```python
#!/usr/bin/env python3
"""
Search entire Kazhdan-Lusztig columns on slices indexed by transport matrices.
Rows are consecutive value blocks, columns consecutive position blocks. A
matrix denotes the longest permutation in its double coset, not the shortest.
Both block systems can be nontrivial; this is ordinary, not parabolic, P.

The main construction moves one or two strands across cuts between large
descending blocks. The diagonal multiplicities grow without increasing the
number of cuts. A second construction fattens tiles of the S10 mu example.
For each top we vary the bottom over ALL double-coset maxima below it.

Exact column algorithm: use T_s^2=(q-1)T_s+q in the ordinary Hecke algebra.
A column F of weight L represents sum_a F[a] T_a with bar(F)=q^(-L) F.
For L=length(w), unit top and the strict degree bounds characterize P:
expanding the bar identity is precisely the R identity in the question.

To merge two descending position blocks of sizes u,v, multiply on the right
by the merged parabolic symmetrizer sum T_sigma, divided by [u]! [v]!.
This raises the bar weight by uv. In a fixed merged coset the new coefficient
is a sum over splits: the weight counts cross inversions, with a Gaussian
binomial for choosing the actual values within each color. Splitting a block
merely reindexes the same coefficients; it does not multiply them.

To build a triangular bar column for a matrix, start with pure tiles sorted
by row, stably sort them by destination column, then merge each destination.
Every merge at the current top is across strictly increasing, disjoint color
ranges. Thus the top length rises by uv, with coefficient one; on swapping
tiles the subsequent split retains this top. The support is the lower ideal:
merging saturates the old ideal by the merged parabolic (subword property).
Finally subtract symmetric multiples of lower triangular bar columns in
descending length order. These need not themselves be KL columns.
"""

import gc
import json
import time
from functools import lru_cache

START = time.monotonic()
HARD = START + 880
SEARCH = START + 810
deadline = HARD


class Budget(Exception):
    pass


def tick():
    if time.monotonic() >= deadline:
        raise Budget("wall-time allowance")


def require(ok, msg):
    if not ok:
        raise ArithmeticError(msg)


# Limits apply to intermediate representations, never to mathematical answers.
DEG = 2048
STATES = 3000
SLOTS = 320000
ONE = (1,)


def poly(v):
    tick()
    while v and not v[-1]:
        v.pop()
        if len(v) % 128 == 0:
            tick()
    if any(c.bit_length() > 2048 for c in v):
        raise Budget("coefficient storage allowance")
    return tuple(v)


def plus(a, b, scale=1, shift=0):
    if not b or not scale:
        return a
    n = max(len(a), len(b) + shift)
    if n > DEG + 1:
        raise Budget("polynomial storage allowance")
    v = list(a) + [0] * (n - len(a))
    for j, c in enumerate(b, shift):
        if j % 128 == 0:
            tick()
        v[j] += scale * c
    return poly(v)


def times(a, b):
    tick()
    if not a or not b:
        return ()
    if a == ONE or b == ONE:
        return b if a == ONE else a
    if len(a) + len(b) - 2 > DEG:
        raise Budget("polynomial storage allowance")
    v = [0] * (len(a) + len(b) - 1)
    for i, t in enumerate(a):
        tick()
        if t:
            for j, s in enumerate(b):
                if not (j & 127):
                    tick()
                v[i + j] += t * s
    return poly(v)


@lru_cache(maxsize=384)
def gaussian(n, k):
    k = min(k, n - k)
    if k * (n - k) > DEG:
        raise Budget("Gaussian storage allowance")
    v = [1]
    for i in range(1, k + 1):
        tick()
        # Multiply by (1-q^(n-k+i))/(1-q^i), exactly in Z[q].
        h = n - k + i
        size = i * (n - k) + 1
        b = v + [0] * (size - len(v))
        for j in range(size):
            if not (j & 127):
                tick()
            if j >= h and j - h < len(v):
                b[j] -= v[j - h]
            if j >= i:
                b[j] += b[j - i]
        v = b
    return poly(v)


def splits(col, size, i=0, prefix=()):
    tick()
    if i == len(col) - 1:
        if 0 <= size <= col[i]:
            yield prefix + (size,)
        return
    for v in range(max(0, size - sum(col[i + 1:])), min(size, col[i]) + 1):
        yield from splits(col, size - v, i + 1, prefix + (v,))


def merge(table, j):
    out = {}
    slots = 0
    for mat, p in table.items():
        tick()
        a, b = mat[j:j + 2]
        h = tuple(i + k for i, k in zip(a, b))
        dest = mat[:j] + (h,) + mat[j + 2:]
        weight = ONE
        cross = small = 0
        for ai, bi in zip(a, b):
            cross += ai * small
            small += bi
            weight = times(weight, gaussian(ai + bi, ai))
        old = out.get(dest, ())
        new = plus(old, times(weight, p), shift=cross)
        slots += len(new) - len(old)
        if slots > SLOTS or len(out) >= STATES and dest not in out:
            raise Budget("merged table allowance")
        out[dest] = new
    return out


def split(table, j, size):
    out = {}
    slots = 0
    for mat, p in table.items():
        tick()
        h = mat[j]
        for a in splits(h, size):
            tick()
            b = tuple(i - k for i, k in zip(h, a))
            slots += len(p)
            if len(out) >= STATES or slots > SLOTS:
                raise Budget("split table allowance")
            out[mat[:j] + (a, b) + mat[j + 1:]] = p
    return out


def triangular(mat):
    r = len(mat[0])
    tiles = [(j, i, col[i]) for i in range(r)
             for j, col in enumerate(mat) if col[i]]
    pure = tuple(tuple(n if i == h else 0 for h in range(r))
                 for _, i, n in tiles)
    table = {pure: ONE}
    for t in range(1, len(tiles)):
        j = t
        while j and tiles[j - 1][0] > tiles[j][0]:
            tick()
            table = split(merge(table, j - 1), j - 1, tiles[j][2])
            tiles[j - 1], tiles[j] = tiles[j], tiles[j - 1]
            j -= 1
    for j in range(len(tiles) - 2, -1, -1):
        tick()
        if tiles[j][0] == tiles[j + 1][0]:
            table = merge(table, j)
    require(table.get(mat) == ONE, "nonunit triangular top")
    return table


def length(mat):
    counts = [0] * len(mat[0])
    inv = 0
    for col in mat:
        higher = 0
        for i in range(len(col) - 1, -1, -1):
            inv += col[i] * higher
            counts[i] += col[i]
            higher += counts[i]
    return inv + sum(v * (v - 1) // 2 for v in counts)


def kl_column(top):
    f = triangular(top)
    L = length(top)
    slots = sum(map(len, f.values()))
    for a in sorted(f, key=length, reverse=True):
        tick()
        if a == top:
            continue
        d = L - length(a)
        p = f[a]
        require(d > 0 and len(p) <= d + 1, "invalid triangular degree")
        first = (d + 1) // 2
        if len(p) <= first:
            continue
        correction = [0] * (len(p))
        for i in range(first, len(p)):
            if not (i & 127):
                tick()
            correction[i] = correction[d - i] = p[i]
        factor = poly(correction)
        for z, h in triangular(a).items():
            tick()
            require(z in f, "lower ideal missing a matrix")
            old = f[z]
            f[z] = plus(old, times(factor, h), -1)
            slots += len(f[z]) - len(old)
            if slots > SLOTS:
                raise Budget("KL column allowance")
        require(len(f[a]) <= first, "degree elimination failed")
    return f


def lift(mat):
    # Largest unused value of each color goes in its earliest position.
    r = len(mat[0])
    end = []
    n = 0
    for i in range(r):
        n += sum(col[i] for col in mat)
        end.append(n)
    w = []
    for col in mat:
        tick()
        for i in range(r - 1, -1, -1):
            w.extend(range(end[i], end[i] - col[i], -1))
            end[i] -= col[i]
    return tuple(w)


def rank_le(a, b):
    counts = [0] * (len(a) + 1)
    for u, v in zip(a, b):
        tick()
        counts[u] += 1
        counts[v] -= 1
        s = 0
        for t in counts[1:]:
            s += t
            if s < 0:
                return False
    return True


def domain(x, w, d):
    n = len(w)
    if d <= 0 or not d % 2:
        return False
    pos = {v: i for i, v in enumerate(x)}
    rel = [pos[v] for v in w]
    seen = set()
    c = 0
    for i in range(n):
        tick()
        if i not in seen:
            c += 1
            while i not in seen:
                tick()
                seen.add(i)
                i = rel[i]
    if d != n + c - 2:
        return False
    for i, j in enumerate(x):
        tick()
        if j == w[i] and (sum(t >= j for t in x[:i]) ==
                          sum(t >= j for t in w[:i])):
            return False
    if not rank_le(x, w):
        return False

    # At the first mismatch move the first available value in (a[i],w[i]]
    # to i. This is a cover. Before its source position, prefix ranks at
    # every affected threshold have slack >=1: compare at threshold w[i],
    # using the occurrence of w[i] in the upper prefix.
    a = list(x)
    group = list(range(n))
    steps = 0
    for i, target in enumerate(w):
        while a[i] != target:
            tick()
            j = next(j for j in range(i + 1, n) if a[i] < a[j] <= target)
            g, h = group[i], group[j]
            if g != h:
                group = [g if t == h else t for t in group]
            a[i], a[j] = a[j], a[i]
            steps += 1
    require(steps == d, "chain length disagrees with matrix gap")
    return len(set(group)) == 1


# Independent ordinary-permutation computation. No transport matrices,
# Gaussian weights, Hecke multiplication, or fast polynomial routines.
def reference(x, w, verify_domain=False):
    n = len(x)

    def inversions(p):
        ans = 0
        for i, v in enumerate(p):
            tick()
            ans += sum(t > v for t in p[:i])
        return ans

    def below(a, b):
        # Componentwise comparison of sorted prefixes is the rank definition.
        for k in range(1, n + 1):
            tick()
            if any(u > v for u, v in zip(sorted(a[:k]), sorted(b[:k]))):
                return False
        return True

    def swap(p, i, j):
        b = list(p)
        b[i], b[j] = b[j], b[i]
        return tuple(b)

    require(below(x, w), "reference: incomparable endpoints")
    gap = inversions(w) - inversions(x)
    layers = [[w]]
    parent = {}
    for _ in range(gap):
        tick()
        nxt = set()
        for b in layers[-1]:
            tick()
            for i, v in enumerate(b):
                tick()
                record = 0
                for j in range(i + 1, n):
                    if record < b[j] < v:
                        record = b[j]
                        a = swap(b, i, j)
                        if a not in nxt and below(x, a):
                            nxt.add(a)
                            parent[a] = (b, i, j)
                            if len(parent) > 40000:
                                raise Budget("direct interval allowance")
        layers.append(list(nxt))
    require(layers[-1] == [x], "reference: incomplete downward interval")
    if verify_domain:
        require(sorted(x) == sorted(w) == list(range(1, n + 1)),
                "reference: invalid permutation")
        # Minimum unrestricted swaps to match the endpoints equals n-c.
        a = list(x)
        swaps = 0
        for i, v in enumerate(w):
            tick()
            if a[i] != v:
                j = a.index(v)
                a[i], a[j] = a[j], a[i]
                swaps += 1
            if x[i] == v:
                require(sum(t < v for t in x[:i]) != sum(t < v for t in w[:i]),
                        "reference: compressible position")
        require(gap > 0 and gap % 2 and gap == 2 * n - swaps - 2,
                "reference: parity or genus failure")
        adj = [[] for _ in x]
        p = x
        while p != w:
            tick()
            p, i, j = parent[p]
            adj[i].append(j)
            adj[j].append(i)
        visited, todo = {0}, [0]
        while todo:
            tick()
            for j in adj[todo.pop()]:
                if j not in visited:
                    visited.add(j)
                    todo.append(j)
        require(len(visited) == n, "reference: disconnected chain")

    @lru_cache(maxsize=20000)
    def R(a, b):
        tick()
        if not below(a, b):
            return ()
        while a != b:
            tick()
            desc = [i for i in range(n - 1) if b[i] > b[i + 1]]
            i = next((h for h in desc if a[h] > a[h + 1]), desc[-1])
            bs = swap(b, i, i + 1)
            aa = swap(a, i, i + 1)
            if a[i] > a[i + 1]:
                a, b = aa, bs
                continue
            t, u = R(aa, bs), R(a, bs)
            v = [0] * (max(len(t), len(u)) + 1)
            for k, s in enumerate(t):
                v[k + 1] += s
            for k, s in enumerate(u):
                v[k + 1] += s
                v[k] -= s
            return tuple(v)
        return (1,)

    P = {w: (1,)}
    try:
        for d in range(1, gap + 1):
            for a in layers[d]:
                tick()
                rhs = [0] * (d + 1)
                for layer in layers[:d]:
                    for z in layer:
                        tick()
                        for i, u in enumerate(R(a, z)):
                            if not (i & 63):
                                tick()
                            if u:
                                for j, v in enumerate(P[z]):
                                    rhs[i + j] += u * v
                p = [rhs[d - k] for k in range((d + 1) // 2)]
                for k, v in enumerate(p):
                    rhs[k] += v
                require(all(rhs[k] == (p[d-k] if d-k < len(p) else 0)
                            for k in range(d + 1)), "reference: R identity failure")
                while p and not p[-1]:
                    p.pop()
                P[a] = tuple(p)
        return P[x]
    finally:
        R.cache_clear()


def transport(sizes, arcs):
    r = len(sizes)
    a = [[0] * r for _ in sizes]
    for i, j, count in arcs:
        a[j][i] += count
    for i in range(r):
        a[i][i] = max(0, sizes[i] - sum(col[i] for col in a))
    return tuple(map(tuple, a))


def path(sizes, weights):
    arcs = []
    for i, v in enumerate(weights):
        arcs.extend(((i, i + 1, v), (i + 1, i, v)))
    return transport(sizes, arcs)


def seed(k, hollow):
    p = (9, 4, 6, 7, 1, 8, 2, 3, 5, 0)
    # This seed is an involution, so its increasing cuts serve on both axes.
    block = [0]
    for a, b in zip(p, p[1:]):
        block.append(block[-1] + (a < b))
    n = block[-1] + 1
    mat = [[0] * n for _ in range(n)]
    for i, v in enumerate(p):
        mat[block[i]][block[v]] += 1
    if hollow:
        mat[2][2] += k - 2
    else:
        mat[block[3]][block[p[3]]] += k - 2
        mat[block[p[3]]][block[3]] += k - 2
    return tuple(map(tuple, mat))


def cases(k):
    yield "rank1", path([k, k], [1])
    yield "path3", path([k] * 3, [1, 1])
    yield "path3-skew", path([k, k + 1, k - 1], [1, 1])
    yield "path4", path([k] * 4, [1, 1, 1])
    yield "double-cut", path([k, k + 1, k, k + 1], [1, 2, 1])
    yield "triangle", transport([k, k + 1, k], [
        (0, 1, 1), (1, 2, 1), (2, 0, 1), (0, 2, 1), (2, 0, 1)])
    yield "crossed", transport([k, k + 1, k + 1, k], [
        (0, 2, 1), (2, 0, 1), (1, 3, 1), (3, 1, 1),
        (0, 1, 1), (1, 2, 1), (2, 0, 1)])
    yield "seed-diagonal", seed(k, True)
    yield "seed-paired", seed(k, False)


def main():
    global deadline
    full = {}
    partial = {}
    eligible = 0
    witness = None
    status = "none_found"
    note = "Only the reported finite matrix slices are excluded."
    verifying = False
    try:
        # Direct checks include a nonconstant polynomial, a three-block
        # interaction, and an asymmetric color transport.
        for top in [path([2, 2], [1]), path([2, 2, 2], [1, 1]),
                    transport([2, 1, 2], [(0, 1, 1), (1, 2, 1), (2, 0, 1)])]:
            f = kl_column(top)
            w = lift(top)
            for a, p in f.items():
                tick()
                require(reference(lift(a), w) == p, "small direct check failed")

        for k in (2, 3, 4, 6, 8, 12, 16, 24, 32, 48, 64,
                  5, 7, 9, 11, 15, 23, 31, 47, 63):
            if time.monotonic() >= SEARCH:
                break
            for name, top in cases(k):
                now = time.monotonic()
                if now >= SEARCH:
                    break
                deadline = min(SEARCH, now + (7 if name.startswith("seed") else 4))
                done = 0
                try:
                    f = kl_column(top)
                    w = lift(top)
                    L = length(top)
                    for a in sorted(f):
                        tick()
                        p = f[a]
                        d = L - length(a)
                        if d > 0 and d % 2 and domain(lift(a), w, d):
                            h = (d - 1) // 2
                            mu = p[h] if h < len(p) else 0
                            if mu > 1:
                                verifying = True
                                deadline = HARD
                                x = lift(a)
                                direct = reference(x, w, verify_domain=True)
                                require(direct == p and len(direct) > h
                                        and direct[h] == mu, "witness disagreement")
                                witness = {"x": x, "w": w, "d": d,
                                           "degree": h, "coefficient": mu}
                            eligible += 1
                        done += 1
                        if witness is not None:
                            break
                    if done == len(f):
                        full.setdefault(name, []).append(k)
                    elif done:
                        partial[name + ":" + str(k)] = done
                    if witness is not None:
                        status = "counterexample"
                        note = "The ordinary R-polynomial identity and a separate saturated chain verify the witness."
                        break
                except Budget:
                    if done:
                        partial[name + ":" + str(k)] = done
                    if verifying:
                        raise
                finally:
                    f = None
                if time.monotonic() >= SEARCH:
                    break
            if witness is not None:
                break
            gc.collect()
    except Exception as exc:
        status, witness = "error", None
        note = "Search or independent verification stopped: " + type(exc).__name__ + ": " + str(exc) + "."
    checked = (
        "For each listed cases(k) top, every lower double-coset maximum x<=w "
        "with its same position/value blocks, including w: "
        + json.dumps(full, sort_keys=True, separators=(",", ":"))
        + "; additional completed lexicographic column-matrix prefix lengths "
        "(family:k): " + json.dumps(partial, sort_keys=True, separators=(",", ":"))
        + "; pairs passing all hypotheses (counting family multiplicity): "
        + str(eligible) + "; unlisted jobs and unfinished suffixes are not claimed."
    )
    print(json.dumps(dict(status=status, checked=checked, witness=witness, note=note),
                     separators=(",", ":")))


if __name__ == "__main__":
    main()
```
