```python
from time import monotonic

START = monotonic()
DEADLINE = START + 875  # Reserve time for independent verification and JSON output.

import json
from itertools import combinations
from math import comb, gcd
from types import SimpleNamespace


class TimeUp(Exception):
    pass


def tick():
    if monotonic() >= DEADLINE:
        raise TimeUp


weight = getattr(int, "bit_count", lambda x: bin(x).count("1"))


def indices(mask):
    while mask:
        b = mask & -mask
        yield b.bit_length() - 1
        mask ^= b


def rotate(x, d, m, full):
    # All callers supply 0 <= d < m.
    return ((x << d) & full) | (x >> (m - d))


def parity(x, m, full):
    """Bit t is the parity of the number of distinct unordered pairs summing to t."""
    q = 0
    while x:  # At most 48 iterations.
        b = x & -x
        x ^= b
        q ^= rotate(x, b.bit_length() - 1, m, full)
    return q


def image(x, bit_images):
    y = 0
    while x:  # At most 48 iterations.
        b = x & -x
        y |= bit_images[b.bit_length() - 1]
        x ^= b
    return y


class Axis:
    """The reflection i -> t-i, with its fixed points and two-point orbits."""

    def __init__(self, m, t):
        self.m, self.t, self.full = m, t, (1 << m) - 1
        self.fixed = []
        self.pairs = []
        pair_of = {}
        for a in range(m):
            b = (t - a) % m
            if a == b:
                self.fixed.append(a)
            elif a < b:
                pair_of[a] = pair_of[b] = len(self.pairs)
                both = (1 << a) | (1 << b)
                diagonal = (1 << ((2 * a) % m)) ^ (1 << ((2 * b) % m))
                self.pairs.append((a, b, both, diagonal))

        # Affine unit maps preserve pair-sum equalities and closure in both
        # directions. This quotient includes all rotations and reflections.
        # Only O(m) maps stabilize a given axis; no subset catalogue is kept.
        self.actions = []
        pair_actions = {}
        for u in range(1, m):
            tick()
            if gcd(u, m) != 1:
                continue
            for v in range(m):
                if (u * t + 2 * v - t) % m:
                    continue
                vertices = tuple(1 << ((u * i + v) % m) for i in range(m))
                pairs = tuple(1 << pair_of[(u * a + v) % m]
                              for a, _, _, _ in self.pairs)
                self.actions.append((vertices, pairs))
                pair_actions[pairs] = None

        self.n = n = len(self.pairs)
        self.ng = len(pair_actions)
        self.top = [max(op[i] for op in pair_actions).bit_length() - 1
                    for i in range(n)]
        self.into = [[[] for _ in range(n)] for _ in range(n)]
        identity = tuple(1 << i for i in range(n))
        for op in pair_actions:
            tick()
            if op != identity:
                for i, b in enumerate(op):
                    self.into[b.bit_length() - 1][i].append(op)

    def singles_word(self, x):
        return sum(((((x >> a) ^ (x >> b)) & 1) << j)
                   for j, (a, b, _, _) in enumerate(self.pairs))


def patterns(ax, s):
    """Stream the greatest singles-word in each axis-stabilizer orbit."""
    if s == 0:
        yield (), 0
        return
    for j in range(ax.n):
        tick()
        if ax.top[j] != j:
            continue
        lower = tuple(i for i in range(j) if ax.top[i] <= j)
        for prefix in combinations(lower, s - 1):
            tick()
            ids = prefix + (j,)
            word = sum(1 << i for i in ids)
            # No image can use a bit above j. Only images containing j
            # can beat this word, and each such map sends some i in ids to j.
            if not any(sum(op[h] for h in ids) > word
                       for i in ids for op in ax.into[j][i]):
                yield ids, word


def add_doubles(ax, available, start, left, x, q):
    """Stream completions, updating the entire pair-parity vector exactly."""
    tick()
    if left == 0:
        if q == 0:
            yield x
        return
    for h in range(start, len(available) - left + 1):
        tick()
        a, b, both, _ = ax.pairs[available[h]]
        nq = (q ^ (1 << ax.t) ^ rotate(x, a, ax.m, ax.full)
              ^ rotate(x, b, ax.m, ax.full))
        yield from add_doubles(ax, available, h + 1, left - 1, x | both, nq)


def lifts(ax, k, fixed, p, ids):
    """Generate precisely the all-even lifts with these fixed and single orbits."""
    m, full = ax.m, ax.full
    if not ids:
        yield from add_doubles(ax, range(ax.n), 0, p, fixed, parity(fixed, m, full))
        return

    base, d = fixed, 0
    for j in ids:
        a, _, both, _ = ax.pairs[j]
        base |= 1 << a
        d |= both

    # R is reflection about this axis. Every lift X has X xor R(X) = d
    # and equals base xor T for a union T of two-point orbits. All-evenness
    # implies Q(X) xor Q(R(X)) = 0. This is LINEAR in T: toggling {a,b}
    # changes it by d*{a,b} xor double(d intersect {a,b}), with cyclic
    # convolution over F_2 and double sending i to 2i modulo m.
    rhs = parity(base, m, full) ^ parity(base ^ d, m, full)
    pivots, tags, kernel = [0] * m, [0] * m, []
    for a, b, both, diagonal in ax.pairs:
        tick()
        col = rotate(d, a, m, full) ^ rotate(d, b, m, full)
        if d & (1 << a):
            col ^= diagonal
        tag = both
        while col:
            j = col.bit_length() - 1
            if not pivots[j]:
                pivots[j], tags[j] = col, tag
                break
            col ^= pivots[j]
            tag ^= tags[j]
        else:
            kernel.append(tag)

    x = base
    while rhs:
        j = rhs.bit_length() - 1
        if not pivots[j]:
            return
        rhs ^= pivots[j]
        x ^= tags[j]

    count = 1 << len(kernel)
    if count > (1 << len(ids)) * comb(ax.n - len(ids), p):
        # A low-rank system can cost more to traverse than the fixed-weight
        # choices themselves. Both traversals stream, including orientations.
        available = tuple(i for i in range(ax.n) if i not in ids)
        x = base
        for step in range(1 << len(ids)):
            tick()
            if step:
                j = ids[(step & -step).bit_length() - 1]
                x ^= ax.pairs[j][2]
            yield from add_doubles(ax, available, 0, p, x, parity(x, m, full))
        return

    for step in range(count):
        tick()
        if step:
            x ^= kernel[(step & -step).bit_length() - 1]
        if weight(x) == k and parity(x, m, full) == 0:
            yield x


def leader(ax, x, p, word):
    # Select a unique representation even when several axes tie. Maximize
    # (pair count, -normalized axis, singles-word, vertex mask) over all
    # axes and affine relabellings. The last component uniquely identifies X.
    m, t = ax.m, ax.t
    counts = [0] * m
    for a, b in combinations(indices(x), 2):
        counts[(a + b) % m] += 1
    if max(counts) != p:
        return False
    for h, c in enumerate(counts):
        tick()
        if c != p:
            continue
        normalized = 0 if m % 2 else h % 2
        if normalized < t:
            return False
        if normalized != t:
            continue
        shift = ((t - h) * ((m + 1) // 2) if m % 2 else (t - h) // 2) % m
        aligned = rotate(x, shift, m, ax.full)
        w = ax.singles_word(aligned)
        for vertices, pairs in ax.actions:
            tick()
            other = image(w, pairs)
            if other > word or (other == word and image(aligned, vertices) > x):
                return False
    return True


def has_m(x, m):
    # Strict reading: the seed consists of three distinct members of I,
    # and only unused members of I may be added. If h equals i or j then
    # r is already present, so every productive rule uses four distinct
    # vertices. In two equal-sum pairs, any three imply the fourth.
    vertices = tuple(indices(x))
    by_sum = [[] for _ in range(m)]
    rules = []
    for i, j in combinations(vertices, 2):
        tick()
        pair = (1 << i) | (1 << j)
        bucket = by_sum[(i + j) % m]
        for other in bucket:
            rules.append(pair | other)
        bucket.append(pair)

    for i, j, h in combinations(vertices, 3):
        tick()
        have = (1 << i) | (1 << j) | (1 << h)
        while have != x:
            tick()
            old = have
            for rule in rules:
                missing = rule & ~have
                if missing and not (missing & (missing - 1)):
                    have |= missing
            if have == old:
                break
        if have == x:
            return True
    return False


def verify(m, vertices):
    """Independent literal verifier: no bitset rules or generator assumptions."""
    if (type(m) is not int or m < 3 or not vertices or len(vertices) % 2
            or any(type(i) is not int or not 0 <= i < m for i in vertices)
            or len(set(vertices)) != len(vertices)):
        raise ValueError("witness outside the domain")

    counts = [0] * m
    for a in range(len(vertices)):
        tick()
        for b in range(a):
            counts[(vertices[a] + vertices[b]) % m] += 1
    if any(n % 2 for n in counts):
        raise ValueError("witness is not all-even")

    target = set(vertices)
    largest = 0
    for seed in combinations(vertices, 3):
        tick()
        present = set(seed)
        while True:
            tick()
            new = set()
            for i, j in combinations(present, 2):
                tick()
                for h in present:
                    r = (i + j - h) % m
                    if r in target and r not in present:
                        new.add(r)
            if not new:
                break
            present.update(new)
        largest = max(largest, len(present))
        if present == target:
            raise ValueError("witness has a generating triple")
    return largest


def schedule():
    axes, jobs = {}, []
    for m in range(36, 49):
        tick()
        ts = (0,) if m % 2 else (0, 1)
        for t in ts:
            axes[m, t] = Axis(m, t)
        for k in (8, 10, 12, 14, 16):
            total = comb(k, 2)
            if total % 2:  # Sum of even bucket counts cannot be odd.
                continue
            blocks = []
            for t in ts:
                ax = axes[m, t]
                for bits in range(1 << len(ax.fixed)):  # At most four choices.
                    fixed = sum(1 << a for j, a in enumerate(ax.fixed) if bits >> j & 1)
                    for p in range(2, k // 2 + 1, 2):
                        # Choose an axis of MAXIMUM pair count. All counts
                        # are even and their sum is total, so m*p >= total.
                        s = k - weight(fixed) - 2 * p
                        if m * p < total or s < 0 or s + p > ax.n:
                            continue
                        # Integer work estimates affect ordering only.
                        cost = (comb(ax.n, s) * (ax.ng + ax.n**2) // ax.ng
                                if s else comb(ax.n, p))
                        blocks.append((cost, t, fixed, p, s))
            blocks.sort()
            jobs.append((sum(b[0] for b in blocks), k, m, blocks))
    jobs.sort()
    return axes, jobs


def search(progress):
    global DEADLINE
    axes, jobs = schedule()
    for _, k, m, blocks in jobs:
        tick()
        progress.job = (m, k)
        progress.blocks = 0
        for _, t, fixed, p, s in blocks:
            ax = axes[m, t]
            progress.block = (t, fixed, p, s)
            progress.patterns = progress.reps = 0
            for ids, word in patterns(ax, s):
                tick()
                for x in lifts(ax, k, fixed, p, ids):
                    tick()
                    if not leader(ax, x, p, word):
                        continue
                    if not has_m(x, m):
                        DEADLINE = START + 890
                        vertices = list(indices(x))
                        largest = verify(m, vertices)
                        progress.reps += 1
                        return {"m": m, "I": vertices, "max_closure_size": largest}
                    progress.reps += 1
                progress.patterns += 1
                progress.reps = 0
            progress.blocks += 1
            progress.block = None
        progress.done.append((m, k))
        progress.job = None
    return None


def main():
    progress = SimpleNamespace(done=[], job=None, block=None, blocks=0,
                               patterns=0, reps=0)
    witness = None
    try:
        witness = search(progress)
        if witness is None:
            status, note = "none_found", "Every admissible orbit in the requested grid has property M."
        else:
            status, note = "counterexample", "Independent pair counts and direct closure from every triple verified the witness."
    except TimeUp:
        status, note = "none_found", "The wall-clock cutoff was reached without a verified counterexample."
    except Exception as exc:
        status, note = "error", f"Search failed with {type(exc).__name__}: {exc}."

    checked = ("All 36<=m<=48 for k=|I| in {10,14} by the pair-count obstruction; "
               f"all admissible affine orbits for complete (m,k) cases {progress.done}")
    if progress.job is not None:
        checked += f"; at (m,k)={progress.job}, first {progress.blocks} complete scheduled blocks"
        if progress.block is not None:
            checked += (f"; in block (axis,fixed_vertex_mask,pairs,singles)={progress.block}, "
                        f"first {progress.patterns} complete patterns in patterns() order, "
                        f"then {progress.reps} admissible leaders in lifts() order")
    print(json.dumps({"status": status, "checked": checked, "witness": witness, "note": note}))


if __name__ == "__main__":
    main()
```
