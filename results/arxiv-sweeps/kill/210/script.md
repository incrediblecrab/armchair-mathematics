```python
from time import monotonic

START = monotonic()
DEADLINE = START + 875

import json
from functools import lru_cache


class Cutoff(Exception):
    pass


def tick():
    if monotonic() >= DEADLINE:
        raise Cutoff


popcount = getattr(int, "bit_count", lambda x: bin(x).count("1"))


def search(n, t, progress):
    m = 1 << n
    top = m - 1
    goal = m // 2

    # Cases are exhausted in increasing t for each n. If t > 3, any two
    # labels without a complementary pair between them could be merged,
    # giving an already ruled-out witness for t-1. Thus every label pair
    # needs two endpoints, which cannot also serve another label pair.
    if t > 3 and t * (t - 1) > goal:
        return None

    # Bit t*x+c represents assigning subset mask x positive label c+1.
    # An unselected subset has label zero. At n <= 8 a board is <= 2048
    # bits. No lists of labelings, subsets, graph edges or permutations.
    all_labels = (1 << t) - 1
    board = (1 << (t * m)) - 1
    lane = board // all_labels

    @lru_cache(maxsize=512)
    def conflicts(v):
        x, c = divmod(v, t)
        down, up = 1, 1 << (t * x)
        bit = 1
        while bit < m:
            tick()
            shift = t * bit
            if x & bit:
                down |= down << shift
            else:
                up |= up << shift
            bit <<= 1
        # Strict reading of the stated prohibition: subset inclusion is
        # non-strict (equality counts). Within a label, comparability is
        # allowed; a complement in a DIFFERENT label is not itself banned.
        other = all_labels ^ (1 << c)
        return (((down | up) * other) | (1 << v)
                | (1 << (t * (top ^ x) + c)))

    def place(pool, fixed, vertices):
        for v in vertices:
            tick()
            b = 1 << v
            if fixed & b:
                continue
            if not (pool & b):
                return None
            pool &= ~conflicts(v)
            fixed |= b
        return pool, fixed

    def pack(pool, fixed, need):
        """Find exactly need further mutually compatible assignments."""
        tick()
        if need == 0:
            return fixed
        distinct = 0
        for c in range(t):
            tick()
            distinct |= pool >> c
        if popcount(distinct & lane) < need:
            return None

        # Greedily form groups of mutually conflicting vertices. At most
        # one vertex per group can be used. Keep only the uncovered mask.
        rest = pool
        groups = 0
        while rest and groups < need - 1:
            tick()
            first = rest & -rest
            closed = conflicts(first.bit_length() - 1)
            group = first
            choices = (rest & closed) ^ first
            while choices:
                tick()
                b = choices & -choices
                group |= b
                choices = (choices ^ b) & conflicts(b.bit_length() - 1)
            rest ^= group
            if (pool & closed) == group:
                # first conflicts with nothing outside this group. A
                # maximum packing can take it instead of any group member.
                # All required nonempty labels are already fixed in pack().
                fixed |= first
                pool ^= group
                need -= 1
            else:
                groups += 1

        if not rest:
            return None
        if need == 1:
            return fixed | (rest & -rest)

        # The covered, non-fixed groups cannot supply need vertices.
        # Branch on the first selected uncovered vertex, excluding earlier
        # alternatives from subsequent branches.
        while rest:
            tick()
            b = rest & -rest
            rest ^= b
            pool ^= b
            result = pack(pool & ~conflicts(b.bit_length() - 1),
                          fixed | b, need - 1)
            if result is not None:
                return result
        return None

    swaps = []
    for d in range(n):
        tick()
        shift = t * (1 << d)
        swaps.append((shift, board // ((1 << shift) + 1)))

    def reflect(bits):
        # Move each lane entry for x to [n]\x without changing its label.
        for shift, low in swaps:
            tick()
            bits = ((bits & low) << shift) | ((bits >> shift) & low)
        return bits

    def require_pairs(pool, fixed):
        tick()
        left = goal - popcount(fixed)
        possible = pool | fixed
        reflected = reflect(possible)
        fixed_reflected = reflect(fixed)
        best = None
        best_count = m + 1
        cost = 0
        for i in range(t):
            tick()
            for j in range(i + 1, t):
                tick()
                fi, fj = fixed >> i, fixed_reflected >> j
                if fi & fj & lane:
                    continue
                opts = (possible >> i) & (reflected >> j) & lane
                count = popcount(opts)
                if count == 0:
                    return None
                cost += 1 if opts & (fi | fj) else 2
                if cost > left:
                    return None
                if count < best_count:
                    best_count, best = count, (i, j, opts)

        if best is None:
            return pack(pool, fixed, left)
        i, j, opts = best
        while opts:
            tick()
            b = opts & -opts
            opts ^= b
            pos = b.bit_length() - 1
            x = pos // t
            state = place(pool, fixed, (pos + i, t * (top ^ x) + j))
            if state is not None:
                result = require_pairs(*state)
                if result is not None:
                    return result
        return None

    # Neither the empty nor full subset can occur: each is comparable
    # with every member of every other nonempty label. Their complement
    # pair is therefore empty. To reach half the cube, some other pair
    # A,B=A^c must be doubly occupied, necessarily by different labels.
    # A third-label member C must meet AND miss each side of this split.
    for a in range(2, n // 2 + 1):
        tick()
        b = n - a
        A = (1 << a) - 1
        B = top ^ A
        for p in range(1, a):
            tick()
            for q in range(1, b):
                tick()
                # Coordinate permutations normalize A and C within the
                # split. Global complementation and swapping labels 1,2
                # preserve the root while replacing (p,q) by (a-p,b-q).
                if (p, q) > (a - p, b - q):
                    continue
                C = ((1 << p) - 1) | (((1 << q) - 1) << a)
                anchors = (t * A, t * B + 1, t * C + 2)
                if t > 3:
                    # In this case labels 3,4 also have a complementary
                    # pair; choose C from that pair before normalizing it.
                    anchors += (t * (top ^ C) + 3,)
                state = place(board, 0, anchors)
                if state is not None:
                    pool, fixed = state
                    if t == 3:
                        result = pack(pool, fixed, goal - popcount(fixed))
                    else:
                        result = require_pairs(pool, fixed)
                    if result is not None:
                        return result
                progress["last_root"] = (a, p, q)
    return None


def decode(n, t, selected):
    families = [[] for _ in range(t)]
    while selected:
        tick()
        b = selected & -selected
        selected ^= b
        x, c = divmod(b.bit_length() - 1, t)
        subset = []
        for j in range(n):
            tick()
            if x & (1 << j):
                subset.append(j + 1)
        families[c].append(subset)
    return {"n": n, "t": t, "families": families}


def verify(w):
    # Independent definition-level verification of the serialized form:
    # ordinary sets, no graph, symmetry reductions or packed predicates.
    n, t, families = w["n"], w["t"], w["families"]
    if not (type(n) is int and type(t) is int and 3 <= t <= n
            and len(families) == t):
        raise ValueError("invalid parameters or label count")
    universe = frozenset(range(1, n + 1))
    earlier = []
    total = 0
    for members in families:
        tick()
        if not members:
            raise ValueError("empty family")
        family = set()
        for raw in members:
            tick()
            x = frozenset(raw)
            if len(x) != len(raw) or not x <= universe or x in family:
                raise ValueError("invalid or repeated subset")
            if universe - x in family:
                raise ValueError("complementary members of one family")
            for other in earlier:
                tick()
                for y in other:
                    tick()
                    if x <= y or y <= x:
                        raise ValueError("comparable members of different families")
            family.add(x)
        total += len(family)
        earlier.append(family)
    if total != 1 << (n - 1):
        raise ValueError("wrong total size")


def main():
    global DEADLINE
    done = []
    active = None
    progress = {"last_root": None}
    verifying = False

    def report(status, witness, note):
        checked = f"Fully excluded total 2^(n-1) for (n,t) in {done}"
        if active is not None:
            last = progress["last_root"]
            checked += f"; at {active}, "
            if last is None:
                checked += "no complete canonical root claimed"
            else:
                checked += (f"canonical roots (|A|,|C intersect A|,|C intersect A^c|)"
                            f" through {last} inclusive exhausted in lexicographic order")
            checked += "; incomplete roots not counted"
        return dict(status=status, checked=checked, witness=witness, note=note)

    try:
        # Proposition 4.2 supplies the lower bound and excludes larger
        # totals. No exhaustive exclusion of the upper value was reported.
        # Start with the smallest cases and go one n beyond the suggested 7.
        for n in range(3, 9):
            tick()
            for t in range(3, n + 1):
                tick()
                active = (n, t)
                progress["last_root"] = None
                selected = search(n, t, progress)
                if selected is not None:
                    verifying = True
                    DEADLINE = START + 892
                    witness = decode(n, t, selected)
                    verify(witness)
                    return report("counterexample", witness,
                                  "The displayed families directly verify a total one above the conjectured maximum.")
                done.append(active)
                active = None
        return report("none_found", None,
                      "The finite search excluded the upper value throughout the listed range.")
    except Cutoff:
        if verifying:
            return report("error", None,
                          "The candidate could not be independently verified within the time budget.")
        return report("none_found", None,
                      "The wall-time cutoff stopped the search without a verified counterexample.")
    except Exception as exc:
        return report("error", None, f"{type(exc).__name__}: {exc}.")


if __name__ == "__main__":
    print(json.dumps(main(), separators=(",", ":")))
```
