```python
from collections import Counter
from time import monotonic

cases = {
    14: [277],
    18: [37455],
    20: [69907, 69911, 69915, 101611],
    21: [181707, 299599, 299741, 299851],
    22: [9589],
}

def rot(x, t, n):
    return ((x << t) & ((1 << n) - 1)) | (x >> (n - t))

def histogram(n, B):
    full = (1 << n) - 1
    windows = [rot(B, t, n) for t in range(n)]
    w = {full: 1}
    for i in range(n):
        keep = sum(1 << t for t, z in enumerate(windows) if not (z >> i) & 1)
        u = w.copy()
        for m, k in w.items():
            v = m & keep
            u[v] = u.get(v, 0) + k
        w = u
    assert sum(w.values()) == 1 << n
    assert sum(k for m, k in w.items() if m & 1) == 1 << (n - B.bit_count())
    return w

# Exact reduction: write R = 2^G \ (I union N(I)). Partition R by
# its restriction to B. The largest of the 2^b cells, joined to I,
# is an agreement family: every pair agrees everywhere on some B+t.
# Coordinate up-compressions preserve this property: if only x moves
# and agreements shrink against an unmoved 0-bit y, y with bit 1 was
# already present; compare that original set against the original x.
# In the resulting upset, compare A to D union (G \ (A union D));
# their agreement set is precisely A intersect D. Thus the base
# AND-clique optimum alpha >= |I|+|R|/2^b. Conversely a maximum
# AND-clique has R empty, so max surplus = 2^b alpha - 2^n.
# This lets integer upper bounds for the weighted mask clique give
# exact objective optima, without assuming that optimal I is maximal.

def solve(n, B, budget):
    end = monotonic() + budget
    w = histogram(n, B)
    target = 1 << (n - B.bit_count())
    groups = {}
    seen = set()
    for m in sorted(w):
        if m in seen or m.bit_count() < 2:
            continue
        orb = {rot(m, t, n) for t in range(n)}
        seen.update(orb)
        assert all(w[z] == w[m] for z in orb)
        groups[m] = orb
    # In a clique without singleton masks choose a member minimizing
    # (popcount, orbit representative); rotate that member to its rep.
    roots = sorted(groups, key=lambda x: (x.bit_count(), x))
    eligible = {x for x in w if x.bit_count() >= 2}
    residual = []
    total = sum(w[x] for x in eligible)
    for m in roots:
        if total <= target:
            break
        a = [z for z in eligible if m & z]
        upper = sum(w[z] for z in a)
        if upper > target:
            residual.append((upper, m, a))
        eligible.difference_update(groups[m])
        total -= w[m] * len(groups[m])

    # Split into bins of pairwise disjoint masks: a clique takes at
    # most one weight from each bin. Process descending weights, so
    # the price of a bin is its first element's weight.
    def color(a):
        bins = []
        cost = 0
        for z in sorted(a, key=lambda x: (-w[x], -x.bit_count(), x)):
            for j, mask in enumerate(bins):
                if not mask & z:
                    bins[j] |= z
                    break
            else:
                bins.append(z)
                cost += w[z]
        return cost

    class Timeout(Exception):
        pass
    nodes = 0
    def search(a, selected, score):
        nonlocal nodes
        nodes += 1
        if monotonic() >= end:
            raise Timeout
        if score > target:
            return selected
        if score + sum(w[x] for x in a) <= target:
            return None
        if score + color(a) <= target:
            return None
        # Branch on a mask incompatible with many others; a universal
        # mask, if encountered, can always be included.
        sample = sorted(a, key=lambda x: (x.bit_count(), -w[x], x))[:12]
        v = max(sample, key=lambda x: sum(w[y] for y in a if not x & y))
        rest = [y for y in a if y != v]
        near = [y for y in rest if y & v]
        hit = search(near, selected + [v], score + w[v])
        if hit or len(near) == len(rest):
            return hit
        return search(rest, selected, score)

    closed = 0
    for upper, m, a in sorted(residual, key=lambda q: q[0]):
        try:
            hit = search([z for z in a if z != m], [m], w[m])
        except (Timeout, RecursionError):
            break
        if hit:
            # Independent verification: enumerate actual S, reconstruct
            # every witness, then test every distinct selected mask pair.
            windows = [rot(B, t, n) for t in range(n)]
            ww = Counter(sum(1 << t for t, W in enumerate(windows) if S & W == W)
                         for S in range(1 << n))
            assert ww == w and all(x & y for x in hit for y in hit)
            count = sum(ww[x] for x in hit)
            bad = sum(k for x, k in ww.items() if any(not x & y for y in hit))
            gain = ((1 << B.bit_count()) - 1) * count - bad
            assert gain > 0
            print("WIN n B selected_masks |I| |N| gain", n, B, hit, count, bad, gain,
                  flush=True)
            return True
        closed += 1
    print("n B b masks zero_weight star root_orbits coarse_survivors closed nodes result",
          n, B, B.bit_count(), len(w), w.get(0, 0), target, len(roots), len(residual),
          closed, nodes, "OPT_SURPLUS=0" if closed == len(residual) else "unresolved",
          flush=True)
    return False

won = False
for n, bases in cases.items():
    for m in bases:
        for B in (m ^ ((1 << n) - 1), m):
            if solve(n, B, 7):
                won = True
                break
        if won:
            break
    if won:
        break
```
