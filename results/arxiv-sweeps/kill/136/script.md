```python
from time import monotonic

DEADLINE = monotonic() + 880  # Leave time to unwind and print the result.

import json
from collections import defaultdict
from hashlib import blake2s
from itertools import combinations, islice
from struct import unpack


class TimeUp(Exception):
    pass


def tick():
    if monotonic() >= DEADLINE:
        raise TimeUp


POPCOUNT = tuple(bin(m).count("1") for m in range(16))


def types(d):
    # Enumerate by r, then lexicographically. Subtracting one from each
    # endpoint leaves an ordinary positive composition of d-2.
    for r in range(4, 8):
        for cuts in combinations(range(1, d - 2), r - 1):
            tick()
            p = (0,) + cuts + (d - 2,)
            a = [y - x for x, y in zip(p, p[1:])]
            a[0] += 1
            a[-1] += 1
            a = tuple(a)
            if a <= a[::-1]:
                yield a


def factors(weights, limit):
    total = sum(weights)
    rows = []
    for leaves in range(limit):
        tick()
        # Fix the path vertex color; each attached leaf independently
        # takes any allowed color other than its parent's.
        rows.append(tuple(w * (total - w) ** leaves for w in weights))
    return rows


def path_value(a, rows):
    x, y, z, h = rows[a[0] - 1]
    for size in a[1:]:
        tick()
        s = x + y + z + h
        f, g, j, k = rows[size - 1]
        x, y, z, h = f * (s - x), g * (s - y), j * (s - z), k * (s - h)
    return x + y + z + h


def full_polynomial(a):
    # At each fixed t-degree, encode q-coefficients as integer digits.
    # No coefficient reaches the radix: there are at most 4**d maps.
    q = 1 << (2 * sum(a) + 1)
    weights = (1, q, q**2, q**3)
    values = [0] * 16
    for mask in range(1, 16):
        tick()
        palette = tuple(w if mask & (1 << c) else 0
                        for c, w in enumerate(weights))
        values[mask] = path_value(a, factors(palette, max(a)))

    # Strict reading: t counts colors actually used, not colors allowed.
    # Subset inversion changes "used only colors in S" to "used exactly S".
    for bit in (1, 2, 4, 8):
        for mask in range(16):
            if mask & bit:
                values[mask] -= values[mask ^ bit]
    result = [0] * 5
    for mask, value in enumerate(values):
        result[POPCOUNT[mask]] += value
    return tuple(result)


def possibly_seen(value, marks):
    # Fixed-size negative filter, not an equality test. A positive always
    # causes a replay; neither hash collisions nor saturation lose a pair.
    raw = value.to_bytes((value.bit_length() + 7) // 8, "little")
    words = unpack("<4I", blake2s(raw, digest_size=16).digest())
    present = True
    for word in words:
        i = (word >> 3) & (len(marks) - 1)
        bit = 1 << (word & 7)
        if not (marks[i] & bit):
            present = False
            marks[i] |= bit
    return present


def graph(a):
    g = [[] for _ in range(sum(a))]

    def edge(v, w):
        g[v].append(w)
        g[w].append(v)

    leaf = len(a)
    for v, size in enumerate(a):
        tick()
        if v:
            edge(v - 1, v)
        for _ in range(size - 1):
            tick()
            edge(v, leaf)
            leaf += 1
    return g


def recover_type(g):
    # In this search domain the non-leaves induce exactly the internal
    # path. An unlabelled isomorphism must preserve it up to reversal.
    core = {v for v, row in enumerate(g) if len(row) > 1}
    spine = {v: [w for w in g[v] if w in core] for v in core}
    ends = [v for v in core if len(spine[v]) == 1]
    if len(ends) != 2:
        raise ValueError("the internal path does not have two ends")
    prev, v = -1, ends[0]
    seen, a = set(), []
    while True:
        tick()
        if v in seen:
            raise ValueError("cycle in the internal path")
        seen.add(v)
        a.append(1 + len(g[v]) - len(spine[v]))
        onward = [w for w in spine[v] if w != prev]
        if not onward:
            break
        if len(onward) != 1:
            raise ValueError("branch in the internal path")
        prev, v = v, onward[0]
    if seen != core or sum(a) != len(g):
        raise ValueError("the internal path and its leaves do not cover the graph")
    a = tuple(a)
    return min(a, a[::-1])


def definition_table(g):
    # Independent verifier on adjacency lists: no path formula, palette
    # inversion, evaluation, or digit packing. Each dictionary counts maps
    # by (sum of colors, exact used-color mask), conditional on root color.
    parent = {0: -1}
    order = [0]
    for v in order:
        tick()
        for w in g[v]:
            if w == parent[v]:
                continue
            if w in parent:
                raise ValueError("verification graph is not a tree")
            parent[w] = v
            order.append(w)
    if len(order) != len(g):
        raise ValueError("verification graph is disconnected")

    sub = {}
    for v in reversed(order):
        tick()
        acc = [{(c, 1 << c): 1} for c in range(4)]
        for w in g[v]:
            tick()
            if parent[w] != v:
                continue
            child = sub.pop(w)
            merged = [defaultdict(int) for _ in range(4)]
            for c, left in enumerate(acc):
                for h, right in enumerate(child):
                    if h == c:
                        continue
                    for (i, m), x in left.items():
                        tick()
                        for (j, b), y in right.items():
                            tick()
                            merged[c][i + j, m | b] += x * y
            acc = merged
        sub[v] = acc

    table = defaultdict(int)
    for root_color_table in sub[0]:
        for (weight, mask), count in root_color_table.items():
            tick()
            table[weight, POPCOUNT[mask]] += count
    return dict(table)


def self_check():
    a = (2, 1, 3, 2)
    d = sum(a)
    digits = [0] * 5
    at_two = 0
    for (s, k), count in definition_table(graph(a)).items():
        tick()
        digits[k] += count << ((2 * d + 1) * s)
        at_two += count << s
    if (tuple(digits) != full_polynomial(a) or
            at_two != path_value(a, factors((1, 2, 4, 8), d))):
        raise ArithmeticError("path computation failed its independent self-check")


def verify(a, b, d):
    g, h = graph(a), graph(b)
    if len(g) != d or len(h) != d:
        raise ValueError("wrong witness order")
    ca, cb = recover_type(g), recover_type(h)
    if ca != a or cb != b or ca == cb:
        raise ValueError("witness failed the unlabelled caterpillar check")
    if definition_table(g) != definition_table(h):
        raise ArithmeticError("independent coefficient tables disagree")
    return {"format": "zero-based adjacency lists", "C": g, "D": h}


def main():
    prefixes = {}
    peers = 0
    witness = None
    status = "none_found"
    note = "The specified search range was exhausted without a collision."
    try:
        self_check()
        # Different orders cannot collide: B_4(1,1) = 4*3**(d-1) on a tree.
        # Keep the filter across all r at each d, including r=5 at d=30.
        for d in range(26, 31):
            tick()
            prefixes[d] = 0
            marks = bytearray(1 << 24)  # 16 MiB; no catalogue of trees.
            rows = factors((1, 2, 4, 8), d)
            for a in types(d):
                tick()
                value = path_value(a, rows)  # Exact B_4(a;2,1).
                if possibly_seen(value, marks):
                    polynomial = None
                    for b in islice(types(d), prefixes[d]):
                        tick()
                        if path_value(b, rows) == value:
                            if polynomial is None:
                                polynomial = full_polynomial(a)
                            if full_polynomial(b) == polynomial:
                                witness = verify(b, a, d)
                                peers += 1
                                break
                        peers += 1
                if witness is not None:
                    break
                prefixes[d] += 1
                peers = 0
            if witness is not None:
                status = "counterexample"
                note = "Independent graph-based counting confirmed identical coefficient tables for nonisomorphic caterpillars."
                break
    except TimeUp:
        note = "The wall-time guard stopped the search at the reported coverage."
    except Exception as exc:
        status = "error"
        witness = None
        note = f"The search failed with {type(exc).__name__}: {exc}."

    counts = ", ".join(f"{n}:{k}" for n, k in prefixes.items())
    checked = (
        "At each d:k in {" + counts + "}, all unordered distinct pairs among "
        "zero-based ranks [0,k) at order d; rank types by (r,a) lexicographically "
        "with 4<=r<=7, sum(a)=d, all entries positive, both ends >=2, and "
        "a<=reverse(a); entry a_i gives a_i-1 attached leaves."
    )
    if peers:
        checked += (f" Also at d={d}, rank {prefixes[d]} was compared with "
                    f"ranks [0,{peers}).")
    print(json.dumps({"status": status, "checked": checked,
                      "witness": witness, "note": note}))


if __name__ == "__main__":
    main()
```
