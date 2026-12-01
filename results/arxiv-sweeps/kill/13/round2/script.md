```python
#!/usr/bin/env python3
"""
Search structured families of permutation tops, not permutations in lexicographic
order. Positions and variable indices are zero-based internally.

For a chain C and a variable interval I, let f_C(I) count the swap intervals
wholly contained in I. This is the least degree in I of any product of C.
Moreover, a degree-d monomial m belongs to a d-step chain C iff
    deg_I(m) >= f_C(I) for every consecutive interval I.
Indeed, match the steps to the variable copies in m. Hall's condition is that
every set S of variables has enough copies for all steps confined to S.
It suffices to test consecutive intervals: a step confined to S is confined
to exactly one consecutive component of S.

Thus a chain realizes the union iff it simultaneously attains every coordinate
minimum of f. We compute those minima over ALL chains for each tested bottom.
A capped search only decides finished layers; it never concludes that a top
is good merely because selected bottoms were good.
"""

import time

START = time.monotonic()
DEADLINE = START + 810
HARD_DEADLINE = START + 883

import json
import random
from bisect import bisect_left
from functools import lru_cache


class Deadline(Exception):
    pass


def tick():
    if time.monotonic() >= DEADLINE:
        raise Deadline


WORDS = (
    "4231", "541632", "5276143", "5472163",
    "54821A9376", "5482A19376", "64821A9375", "6482A19375",
)
PAT = tuple(tuple(int(c, 16) for c in word) for word in WORDS)
CAP = 1800


def pattern_plan(p):
    guides = []
    for j, x in enumerate(p):
        lower = [i for i in range(j) if p[i] < x]
        upper = [i for i in range(j) if p[i] > x]
        guides.append((max(lower, key=p.__getitem__, default=-1),
                       min(upper, key=p.__getitem__, default=-1)))
    return p, guides


PLANS = tuple(map(pattern_plan, PAT))


def listed(w):
    n = len(w)
    le = [0] * (n + 1)
    for i, x in enumerate(w):
        le[x] = 1 << i
    for x in range(1, n + 1):
        le[x] |= le[x - 1]

    for p, guides in PLANS:
        tick()
        k = len(p)
        if k > n:
            continue
        chosen = [0] * k

        def extend(j, start):
            tick()
            if j == k:
                return True
            x = p[j]
            lo, hi = x, n - k + x
            l, h = guides[j]
            if l >= 0:
                lo = max(lo, chosen[l] + x - p[l])
            if h >= 0:
                hi = min(hi, chosen[h] - p[h] + x)
            if lo > hi:
                return False
            bits = (le[hi] ^ le[lo - 1]) & (
                ((1 << (n - k + j + 1)) - 1) & (-1 << start)
            )
            while bits:
                tick()
                bit = bits & -bits
                bits -= bit
                i = bit.bit_length() - 1
                chosen[j] = w[i]
                if extend(j + 1, i + 1):
                    return True
            return False

        if extend(0, 0):
            return True
    return False


def puncture(seed):
    p = PAT[(4 + seed) % len(PAT)]
    i = (3 * seed + seed // len(PAT)) % len(p)
    return tuple(x - (x > p[i]) for j, x in enumerate(p) if j != i)


def construct(job):
    family = job % 3
    q = 1 + (job // 3) % 12
    seed = job // 36
    rng = random.Random(19073 + 1009 * seed + family)
    core = puncture(seed)

    if family == 0:
        # Inflate two entries of a punctured obstruction by monotone blocks.
        i, j = rng.sample(range(len(core)), 2)
        sizes = [1] * len(core)
        sizes[i] = sizes[j] = q + 1
        by_value = dict(zip(core, sizes))
        w = []
        for t, x in enumerate(core):
            tick()
            start = 1 + sum(by_value[y] for y in range(1, x))
            block = range(start, start + sizes[t])
            w.extend(reversed(block) if t == i or seed % 2 == 0 else block)
        return tuple(w)

    if family == 1:
        # Two decreasing cells shuffled in position order give a domino:
        # a 1324 would need an increasing triple. Reverse position order.
        m = 4 + q
        colors = [0] * m + [1] * m
        rng.shuffle(colors)
        heads = [m, 2 * m]
        w = []
        for c in colors:
            tick()
            w.append(heads[c])
            heads[c] -= 1
        return tuple(reversed(w))

    # Grow a punctured core by insertions. Prefer interior non-bonded points
    # to direct sums or twins, but test actual pattern avoidance at every step.
    w = core
    for _ in range(2 * q):
        tick()
        n = len(w)
        slots = [(i, x) for i in range(n + 1) for x in range(1, n + 2)]
        rng.shuffle(slots)

        def priority(slot):
            i, x = slot
            return (i in (0, n) or x in (1, n + 1),
                    any(y in (x - 1, x) for y in w[max(0, i - 1):i + 1]))

        slots.sort(key=priority)
        for i, x in slots:
            tick()
            shifted = tuple(y + (y >= x) for y in w)
            candidate = shifted[:i] + (x,) + shifted[i:]
            if not listed(candidate):
                w = candidate
                break
        else:
            raise RuntimeError("no avoiding extension of punctured core")
    return w


@lru_cache(maxsize=8)
def geometry(n):
    # Independent integer lanes, with a guard bit above any chain length.
    width = (n * (n - 1) // 2).bit_length() + 1
    left = [0] * n
    right = [0] * n
    unit = 1
    ones = 0
    for l in range(n - 1):
        tick()
        for r in range(l + 1, n):
            left[l] |= unit
            right[r] |= unit
            ones |= unit
            unit <<= width
    for a in range(1, n):
        left[a] |= left[a - 1]
    for b in range(n - 2, -1, -1):
        right[b] |= right[b + 1]
    increments = [[x & y for y in right] for x in left]
    return width - 1, ones << (width - 1), increments


def lane_min(x, y, shift, guards):
    flags = ((x | guards) - y) & guards
    mask = flags - (flags >> shift)
    return x ^ ((x ^ y) & mask)


def swapped(v, a, b):
    return v[:a] + (v[b],) + v[a + 1:b] + (v[a],) + v[b + 1:]


@lru_cache(maxsize=32)
def rank_lanes(n):
    shift = n.bit_length()
    width = shift + 1
    units = [0]
    for _ in range(n):
        units.append((units[-1] << width) | 1)
    return units, [x << shift for x in units]


def down(v, floor=None):
    n = len(v)
    tight = None
    if floor is not None:
        # At each prefix, count entries >= t in v minus those in floor.
        # A downward swap may not decrement any zero count. This is safe
        # even using only necessity: every upward step increases these counts
        # weakly, so no path starting at floor can visit a pruned vertex.
        units, marks = rank_lanes(n)
        tight = []
        slack = 0
        for x, y in zip(v, floor):
            tick()
            slack += units[x] - units[y]
            positive = (slack + marks[n] - units[n]) & marks[n]
            tight.append(marks[n] ^ positive)

    for a, x in enumerate(v):
        tick()
        record = blocked = 0
        for b in range(a + 1, n):
            if tight is not None:
                blocked |= tight[b - 1]
            y = v[b]
            if record < y < x:
                record = y
                if tight is None or not (blocked & (marks[x] - marks[y])):
                    yield a, b


def walk_bottom(w, job, probe):
    rng = random.Random(17011 * job + 3109 * probe + 59)
    q = 1 + (job // 3) % 12
    steps = 4 + q // 2 + 3 * probe + (job // 36) % 3
    v = w
    used = set()
    for _ in range(steps):
        tick()
        moves = list(down(v))
        if not moves:
            break
        if probe == 1:
            a, b = rng.choice(moves)
        else:
            # Try to span distant positions while tying new swaps to old ones.
            def score(move):
                a, b = move
                return ((a in used) != (b in used), b - a, rng.randrange(1024))

            a, b = max(rng.sample(moves, min(6, len(moves))), key=score)
        used.update((a, b))
        v = swapped(v, a, b)
    return v


def layers(w, floor, log):
    shift, guards, inc = geometry(len(w))
    current = {w: (0, True)}
    seen = 1
    log["depth"] = 0
    log["pairs"] += 1
    while current:
        tick()
        nxt = {}
        for v, (cost, attained) in current.items():
            tick()
            for a, b in down(v, floor):
                tick()
                child = swapped(v, a, b)
                added = cost + inc[a][b]
                old = nxt.get(child)
                if old is None:
                    if seen + len(nxt) >= CAP:
                        return "cap", None
                    nxt[child] = (added, attained)
                else:
                    best, ok = old
                    merged = lane_min(best, added, shift, guards)
                    nxt[child] = (merged, (ok and merged == best) or
                                          (attained and merged == added))
        if not nxt:
            return "complete", None
        # Every parent of a retained child on any path to w is retained:
        # its prefix counts are at least the child's. All parents are in
        # the previous layer since a cover changes inversion count by one.
        seen += len(nxt)
        log["depth"] += 1
        log["pairs"] += len(nxt)
        for v, (_, ok) in nxt.items():
            if not ok:
                return "bad", v
        current = nxt
    raise RuntimeError("lost search frontier")


# Independent verification: increasing VALUE order instead of position order.
def listed_again(w):
    n = len(w)
    pos = {x: i for i, x in enumerate(w)}
    for p in PAT:
        tick()
        k = len(p)
        order = sorted(range(k), key=p.__getitem__)
        used = []

        def place(j, first):
            tick()
            if j == k:
                return True
            for x in range(first, n - (k - j - 1) + 1):
                tick()
                if all((t < pos[x]) == (order[h] < order[j])
                       for h, t in enumerate(used)):
                    used.append(pos[x])
                    if place(j + 1, x + 1):
                        return True
                    used.pop()
            return False

        if place(0, 1):
            return True
    return False


def has_product(chain, product):
    # Match each factor, earliest deadline first, to its first available copy.
    copies = sorted(product)
    for a, b in sorted(chain, key=lambda e: e[1]):
        tick()
        i = bisect_left(copies, a)
        if i == len(copies) or copies[i] >= b:
            return False
        copies.pop(i)
    return not copies


def explicit_products(chain):
    products = {()}
    for a, b in chain:
        tick()
        nxt = set()
        for m in products:
            tick()
            for x in range(a, b):
                nxt.add(tuple(sorted(m + (x,))))
        products = nxt
    return products


class VerifiedBad(Exception):
    def __init__(self, bottom, chain, other, product):
        self.data = {
            "bottom": bottom,
            "tested_chain_swaps": [(a + 1, b + 1) for a, b in chain],
            "other_chain_swaps": [(a + 1, b + 1) for a, b in other],
            "missing_product_variable_indices": [x + 1 for x in product],
        }


def independently_check(w, bottom):
    """Return a verified bad interval or None if every visited bottom is good.

    Enumerate upward covers literally. For each possible first step, append
    a verified union-realizing continuation. If one chain covers the union,
    one of these representatives must do so. We test a representative C of
    least sum_I f_C(I): a universal representative has every f minimal, so
    if it exists EVERY representative of least sum has the same support.
    """
    n = len(w)
    prefixes = [sorted(w[:i]) for i in range(n + 1)]
    memo = {w: (0, ())}

    def visit(v):
        tick()
        if v in memo:
            return memo[v]
        choices = []
        for a in range(n):
            tick()
            for b in range(a + 1, n):
                x, y = v[a], v[b]
                if x >= y or any(x < z < y for z in v[a + 1:b]):
                    continue
                z = list(v)
                z[a], z[b] = z[b], z[a]
                # Sorted prefix order is necessary to reach w. Only the
                # changed prefixes need checking; no sufficiency is assumed.
                if any(any(s > t for s, t in zip(sorted(z[:i]), prefixes[i]))
                       for i in range(a + 1, b + 1)):
                    continue
                suffix = visit(tuple(z))
                if suffix is not None:
                    cost, path = suffix
                    choices.append((cost + (a + 1) * (n - b), ((a, b),) + path))
        if not choices:
            memo[v] = None
            return None

        score, c = min(choices, key=lambda z: z[0])
        if n <= 5:
            sets = [explicit_products(path) for _, path in choices]
            union = set().union(*sets)
            for item, products in zip(choices, sets):
                if products == union:
                    memo[v] = item
                    return item
            own = explicit_products(c)
            for (_, d), products in zip(choices, sets):
                if products - own:
                    raise VerifiedBad(v, c, d, min(products - own))
            raise RuntimeError("inconsistent literal product sets")

        # A violated interval can be shrunk to the span of the C factors
        # confined to it, without increasing the number of confined D factors.
        tests = []
        for l in sorted({a for a, _ in c}):
            tick()
            for r in sorted({b for _, b in c}):
                forced = sum(l <= a and b <= r for a, b in c)
                if forced:
                    tests.append((l, r, forced))
        for _, d in choices:
            tick()
            for l, r, forced in tests:
                tick()
                if sum(l <= a and b <= r for a, b in d) < forced:
                    # Choose outside [l,r) whenever possible, then check the
                    # actual product against both chains by integer matching.
                    m = tuple(a if a < l or a >= r or b <= r else b - 1
                              for a, b in d)
                    if not has_product(d, m) or has_product(c, m):
                        raise RuntimeError("product certificate did not verify")
                    raise VerifiedBad(v, c, d, m)
        memo[v] = (score, c)
        return memo[v]

    try:
        if visit(bottom) is None:
            raise RuntimeError("proposed bottom does not reach top")
    except VerifiedBad as e:
        return e.data
    return None


def run():
    global DEADLINE
    log = dict(done=0, job=None, probe=None, depth=None, pairs=0)
    status, witness = "none_found", None
    note = "No verified disagreement was found in the completed layers."
    verifying = False
    try:
        # Exercise the integer-lane calculation against literal monomial sets.
        for top in ((4, 2, 3, 1), (3, 4, 1, 2), (1,)):
            tick()
            state, _ = layers(top, None, dict(depth=None, pairs=0))
            direct = independently_check(top, tuple(range(1, len(top) + 1)))
            if state == "cap" or (state == "bad") != (direct is not None):
                raise RuntimeError("small-member definition check failed")

        for job in range(36 * 96):
            tick()
            log.update(job=job, probe=None, depth=None)
            w = construct(job)
            n = len(w)
            if n < 1 or sorted(w) != list(range(1, n + 1)):
                raise RuntimeError("construction did not return a permutation")
            contains = listed(w)
            for probe in range(3):
                tick()
                log.update(probe=probe, depth=None)
                floor = None if probe == 0 else walk_bottom(w, job, probe)
                state, bad = layers(w, floor, log)
                if state == "bad" and contains:
                    break
                full_ideal = floor is None or floor == tuple(range(1, n + 1))
                if state == "complete" and full_ideal and not contains:
                    break
                if not ((state == "bad" and not contains) or
                        (state == "complete" and full_ideal and contains)):
                    continue

                verifying = True
                DEADLINE = HARD_DEADLINE
                if listed_again(w) != contains:
                    raise RuntimeError("independent pattern tests disagree")
                bottom = bad if bad is not None else tuple(range(1, n + 1))
                found = independently_check(w, bottom)
                if (found is not None) == contains:
                    raise RuntimeError("independent chain verification disagrees")
                witness = {"top": w}
                if found is not None:
                    witness.update(found)
                    note = "The top avoids all eight patterns but has a verified bad interval."
                else:
                    note = "The top contains a listed pattern but every reachable bottom has a union-realizing chain."
                status = "counterexample"
                break
            if witness is not None:
                break
            log.update(done=job + 1, job=None, probe=None, depth=None)
    except Deadline:
        if verifying:
            status = "error"
            note = "The independent verification did not finish before its deadline."
        else:
            note = "The search reached its time budget without a verified counterexample."
    except Exception as exc:
        status, witness = "error", None
        note = f"{type(exc).__name__}: {exc}."

    checked = (
        f"Deterministic construct(job) jobs 0 <= job < {log['done']} finished; "
        f"active job={log['job']}, probe={log['probe']}, last finished depth={log['depth']}; "
        f"{log['pairs']} bottom/top decisions with probe multiplicity, excluding self-tests. "
        f"Within each job use probe 0 (unrestricted), then walk_bottom probes 1,2, "
        f"in layers() order with cumulative vertex cap {CAP}; discard the whole "
        f"overflow layer, stop a probe at its first bad layer, and stop a job on "
        f"a top decision. No claim about deeper untested bottoms."
    )
    print(json.dumps(dict(status=status, checked=checked, witness=witness, note=note),
                     separators=(",", ":"), allow_nan=False))


if __name__ == "__main__":
    run()
```
