```python
#!/usr/bin/env python3
"""
Search twisted rings of weighted claws, including flower-snark supports.

A layer has a hub and three rail vertices. Between successive layers are
three bundles with a width profile: a permutation of (4,6,7), (5,5,7), or
(5,6,6). If a rail vertex has incoming and outgoing bundle widths a,b, its
spoke to the hub has width 17-a-b. All four vertices therefore have degree
17. The last three bundles may permute the rails. We vary the profiles, not
just the length of a lift of one orientable graph.

Why every admitted graph has minimum cut 17:
* Spokes have widths 3..8. If all layers have rail vertices on both shores,
  each layer contributes at least 3 spoke edges, and there are >=6 layers.
* Otherwise cut the cyclic ordering open at a layer with all three rails on
  shore 0 (complement if necessary). Follow the three rail paths from this
  layer back to it, accounting for the seam permutation. Each path that
  visits shore 1 contributes at least two crossing bundles of width >=4.
  Three such paths suffice. With exactly two, at least one visited layer
  is mixed and contributes >=3 more edges, giving >=19.
* With exactly one such path, take a run of k consecutive vertices on
  shore 1. At each of their layers the spoke contribution is at least that
  vertex's spoke width s: putting the hub on shore 1 instead costs 17-s
  >= s. Together with the two end bundles the cost is at least
  17*k - 2*7*(k-1) >= 17, by summing degrees along the run.
* With no such path a nontrivial cut isolates at least one hub from its
  rails. A singleton attains 17 in every case.

There are 4*n vertices and 34*n edges for n layers. For n>=6 even the
total edge count is insufficient for nine disjoint spanning trees.

The main calculation uses net flow residues. The independent checks use
literal integer outdegrees and a separate cut calculation on vertex shores.
No solver, files, subprocesses, or network access are needed.
"""

import time

START = time.monotonic()

import json
from functools import lru_cache
from itertools import permutations, product

R = 4096
ALL = (1 << R) - 1
DEADLINE = START + 540
IDENTITY = (0, 1, 2)
TWISTS = tuple(permutations(IDENTITY))
PROFILES = tuple(sorted({
    p for base in ((4, 6, 7), (5, 5, 7), (5, 6, 6))
    for p in permutations(base)
}))


class Deadline(Exception):
    pass


def tick():
    if time.monotonic() >= DEADLINE:
        raise Deadline


def permuted(x, p):
    return tuple(x[j] for j in p)


def legal(a, b):
    return all(3 <= 17 - u - v <= 8 for u, v in zip(a, b))


def words():
    # Long nonconstant periods are tried before the exhaustive short words.
    safe = tuple(a for a in PROFILES if min(a) >= 5)
    for k in (7, 17, 31, 61, 127, 257):
        for seed in range(12):
            tick()
            w = [safe[seed % len(safe)]]
            for i in range(1, k):
                tick()
                choices = [a for a in PROFILES if legal(w[-1], a)]
                t = i * i + (2 * seed + 1) * i + bin(i + seed).count("1")
                w.append(choices[t % len(choices)])
            yield ("structured", k, seed), tuple(w)
    for k in range(1, 6):
        for indices in product(range(len(PROFILES)), repeat=k):
            tick()
            yield ("lex", k, indices), tuple(PROFILES[i] for i in indices)


def jobs():
    for key, w in words():
        tick()
        if not all(legal(a, b) for a, b in zip(w, w[1:] + w[:1])):
            continue
        for p in TWISTS:
            if legal(w[-1], permuted(w[0], p)):
                yield key, w, p


NET = tuple(frozenset((2 * i - m) % 9 for i in range(m + 1))
            for m in range(9))


@lru_cache(maxsize=None)
def states(a, sector):
    return tuple(x for x in product(*(sorted(NET[m]) for m in a))
                 if sum(x) % 9 == sector)


@lru_cache(maxsize=None)
def layer(a, b, sector):
    # A rail carries residue x into the layer and y out. The spoke must
    # carry x-y toward the hub; the hub is balanced iff the totals agree.
    dest = states(b, sector)
    allowed = [NET[17 - u - v] for u, v in zip(a, b)]
    rows = []
    for x in states(a, sector):
        tick()
        mask = 0
        for j, y in enumerate(dest):
            if all((u - v) % 9 in s for u, v, s in zip(x, y, allowed)):
                mask |= 1 << j
        rows.append(mask)
    return tuple(rows)


def compose(left, right):
    # Boolean matrix product with bitset rows; equal rows occur frequently.
    tick()
    memo = {0: 0}
    out = []
    for row in left:
        if row not in memo:
            v, ans = row, 0
            while v:
                bit = v & -v
                ans |= right[bit.bit_length() - 1]
                v -= bit
            memo[row] = ans
        out.append(memo[row])
    return tuple(out)


def sector_lengths(w, p, sector):
    # Bit r-1 means a realization for precisely r repetitions in this sector.
    first, last = w[0], w[-1]
    src = states(first, sector)
    seam = permuted(first, p)
    dest = {x: j for j, x in enumerate(states(seam, sector))}
    close = tuple(1 << dest[permuted(x, p)] for x in src)

    prefix = tuple(1 << i for i in range(len(src)))
    for a, b in zip(w, w[1:]):
        tick()
        prefix = compose(prefix, layer(a, b, sector))
    normal = compose(prefix, layer(last, first, sector))
    current = compose(prefix, layer(last, seam, sector))

    # current = normal**t followed by one twisted block. An identical
    # relation implies identical future relations, not merely equal traces.
    seen = {}
    bits = 0
    for t in range(R):
        tick()
        if current in seen:
            h = seen[current]
            span = t - h
            pattern = bits >> h
            while span < R - h:
                tick()
                pattern |= pattern << span
                span *= 2
            return ((bits & ((1 << h) - 1)) | (pattern << h)) & ALL
        seen[current] = t
        if any(row & end for row, end in zip(current, close)):
            bits |= 1 << t
        current = compose(normal, current)
    return bits


def first_r(w):
    return (6 + len(w) - 1) // len(w)


def failure(w, p):
    missing = ALL & ~((1 << (first_r(w) - 1)) - 1)
    # Reversing every edge identifies sectors t and -t, including at the seam.
    for sector in range(5):
        tick()
        missing &= ~sector_lengths(w, p, sector)
        if not missing:
            return None
    return (missing & -missing).bit_length()


# Independent verifier. A word lists the *incoming* profiles of the layers.
# Outgoing bundles of the last layer go to rails p[j] of the first layer.
def block_layers(w, p):
    return tuple(zip(w, w[1:] + (permuted(w[0], p),)))


def repeat_exact(initial, times, step, key):
    # Used only by the independent checks; skip only equal full frontiers.
    frontier = initial
    seen = {}
    i = 0
    while i < times:
        tick()
        k = key(frontier)
        if k in seen:
            times = (times - i) % (i - seen[k])
            for _ in range(times):
                tick()
                frontier = step(frontier)
            return frontier
        seen[k] = i
        frontier = step(frontier)
        i += 1
    return frontier


@lru_cache(maxsize=65536)
def direct_successors(a, b, incoming):
    # incoming[j] is the number of copies directed forward from the
    # previous layer. Try the two actual vertex outdegrees independently.
    options = []
    for u, v, i in zip(a, b, incoming):
        s = 17 - u - v
        rail_options = []
        for j in range(v + 1):
            for degree in (4, 13):
                toward_hub = degree - (u - i) - j
                if 0 <= toward_hub <= s:
                    rail_options.append((j, toward_hub))
        options.append(rail_options)
    result = []
    for (j, e), (k, f), (l, g) in product(*options):
        hub_outdegree = 17 - e - f - g
        if hub_outdegree in (4, 13):
            result.append((j, k, l))
    return tuple(result)


def direct_orientation(w, p, r):
    normal, last = block_layers(w, IDENTITY), block_layers(w, p)

    def advance(frontier, layers):
        for a, b in layers:
            tick()
            nxt = set()
            for x in frontier:
                tick()
                nxt.update(direct_successors(a, b, x))
            frontier = frozenset(nxt)
            if not frontier:
                break
        return frontier

    for start in product(*(range(v + 1) for v in w[0])):
        tick()
        f = repeat_exact(frozenset((start,)), r - 1,
                         lambda v: advance(v, normal), lambda v: v)
        if permuted(start, p) in advance(f, last):
            return True
    return False


@lru_cache(maxsize=None)
def cut_options(a, b, prev):
    # Enumerate both shores of the hub and all three peripheral vertices.
    opts = []
    for curr in range(8):
        rail = sum(a[j] for j in range(3) if (prev ^ curr) & (1 << j))
        for hub in range(2):
            cost = rail + sum(17 - a[j] - b[j] for j in range(3)
                              if ((curr >> j) & 1) != hub)
            seen = int(curr != 7 or hub == 0) | (2 * int(curr != 0 or hub == 1))
            if cost < 17:
                opts.append((curr, seen, cost))
    return opts


def direct_small_cut(w, p, r):
    normal, last = block_layers(w, IDENTITY), block_layers(w, p)

    def advance(costs, layers):
        for a, b in layers:
            tick()
            nxt = {}
            for (prev, flags), old in costs.items():
                for curr, added, cost in cut_options(a, b, prev):
                    k = curr, flags | added
                    if old + cost < nxt.get(k, 17):
                        nxt[k] = old + cost
            costs = nxt
        return costs

    for start in range(8):
        tick()
        f = repeat_exact({(start, 0): 0}, r - 1, lambda v: advance(v, normal),
                         lambda v: tuple(sorted(v.items())))
        end = sum(((start >> p[j]) & 1) << j for j in range(3))
        if (end, 3) in advance(f, last):
            return True
    return False


def main():
    global DEADLINE
    done = 0
    last_done = None
    pending = None

    def coverage():
        text = (
            f"First {done} admissible (profile word,seam permutation) jobs "
            f"in jobs() order, last key/permutation {last_done}; for each, "
            f"every integer r from ceil(6/word_length) through {R}, inclusive"
        )
        if pending is not None:
            text += f"; additionally tested job {pending} over the same range"
        return text

    def report(status, note, witness=None):
        return dict(status=status, checked=coverage(), witness=witness, note=note)

    try:
        for key, w, p in jobs():
            tick()
            r = failure(w, p)
            if r is not None:
                pending = (key, p)
                DEADLINE = START + 865
                # Check the first members directly as well as the actual hit.
                for s in sorted({first_r(w), first_r(w) + 1, r}):
                    tick()
                    if direct_small_cut(w, p, s):
                        return report("error", "A direct cut contradicts the connectivity bound.")
                    feasible = direct_orientation(w, p, s)
                    if s <= r:
                        expected = s < r
                    else:
                        expected = any(
                            sector_lengths(w, p, t) & (1 << (s - 1))
                            for t in range(5)
                        )
                    if feasible != bool(expected):
                        return report("error", "The independent orientation calculations disagree.")
                witness = {
                    "family": "twisted cyclic ring of weighted three-rail claws",
                    "incoming_profiles": w,
                    "repetitions": r,
                    "seam_permutation": p,
                    "construction": (
                        "Repeat the profile word r times to get A[0..n-1]. "
                        "Layer i has hub h_i and rails v_i,j for j=0,1,2. "
                        "For i<n-1 join v_i,j to v_(i+1),j with B_i,j=A[i+1][j] "
                        "copies; join v_(n-1),j to v_0,p[j] with "
                        "B_(n-1),j=A[0][p[j]] copies. Join h_i to v_i,j with "
                        "17-A[i][j]-B_i,j copies. There are no other edges."
                    ),
                }
                return report("counterexample",
                              "Direct shore and outdegree checks confirm the counterexample.",
                              witness)
            done += 1
            last_done = key, p
        return report("none_found", "Every graph in the stated search admits an orientation.")
    except Deadline:
        if pending is not None:
            return report("error", "Independent verification did not finish before the deadline.")
        return report("none_found", "The time limit ended the search after the reported completed prefix.")
    except (ArithmeticError, LookupError, MemoryError, ValueError) as exc:
        return report("error", f"The calculation stopped with {type(exc).__name__}: {exc}.")


if __name__ == "__main__":
    print(json.dumps(main(), separators=(",", ":"), allow_nan=False))
```
