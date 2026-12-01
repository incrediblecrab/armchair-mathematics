```python
import time

START = time.monotonic()
STOP = START + 875  # Leave time for unwinding and printing.
deadline = STOP

import json
from functools import lru_cache
from math import comb, gcd


class TimeLimit(Exception):
    pass


class SpaceLimit(Exception):
    pass


def tick():
    if time.monotonic() >= deadline:
        raise TimeLimit


FRONTIER_CAP = 8192
SEEDS = ((3, 2), (4, 1), (5, 1))


def base(k):
    return ((k + 1) ** 2 + 1) // 2


def cost(pair):
    # Upper bound on the number of normalized starting blocks, before
    # imposing any constraints between different vertices.
    k, m = pair
    b = m * base(k)
    a = b - k * (m - 1)
    return comb(a, m - 1) * comb(a + 1, m) ** (k - 1)


def cases():
    rest = []
    for k in range(2, 11):
        for m in range(1, 9):
            tick()
            if k == 2 and m <= 4:
                continue
            if (k, m) not in SEEDS and m * base(k) <= 150:
                rest.append((k, m))
    return sorted(SEEDS, key=cost) + sorted(rest, key=cost)


def search_pair(k, m, record):
    global deadline
    q = base(k)
    b = m * q
    w = b + 1
    full = (1 << w) - 1
    top = (k - 1) * w
    keep = (1 << top) - 1

    # A row is a bit mask. A block packs its newest row at the low end.
    # Cache masks, not lists of successors or a catalogue of blocks.
    @lru_cache(maxsize=4096)
    def spread(row, radius):
        for _ in range(radius):
            tick()
            row |= (row << 1) | (row >> 1)
        return row & full

    @lru_cache(maxsize=8192)
    def available(block, backward):
        allowed = full
        for j in range(k):
            tick()
            shift = top - j * w if backward else j * w
            row = (block >> shift) & full
            if not row:  # Zero padding of an initial, incomplete block.
                break
            allowed &= ~spread(row, k - 1 - j)
            if not allowed:
                break
        return allowed

    def rows(bits, left, chosen=0):
        if not left:
            yield chosen
            return
        while bits:
            tick()
            p = bits & -bits
            bits -= p
            if left == 1:
                yield chosen | p
            else:
                # The next label must exceed this one by at least k+1.
                yield from rows(bits & -(p << (k + 1)), left - 1, chosen | p)

    def complete(block, length):
        tick()
        if length == k:
            yield block
            return
        for row in rows(available(block, False), m):
            tick()
            yield from complete((block << w) | row, length + 1)

    def roots():
        # Translation puts the global minimum at zero, and rotation puts
        # a vertex carrying zero first. No upper-end label is required.
        for first in rows(full & -(1 << (k + 1)), m - 1, 1):
            tick()
            yield from complete(first, 1)

    def advance(layer, backward):
        out = set()
        for block in layer:
            tick()
            fixed = block >> w if backward else (block & keep) << w
            for row in rows(available(block, backward), m):
                tick()
                out.add(fixed | ((row << top) if backward else row))
                if len(out) > FRONTIER_CAP:
                    raise SpaceLimit
        return out

    def period(root):
        # F contains endpoints of forward walks; R contains starting points
        # of walks back to root. Intersection detects a return of exactly
        # the sum of the two lengths. No adjacency graph is retained.
        f = r = {root}
        mark = (f, r)
        power, age, t, g, first = 1, 0, 0, 0, 0
        recent = False

        def primitive(max_length):
            # The witnessed return lengths generate every residue mod first.
            # A shortest residue path uses at most first-1 generators;
            # thereafter copies of the first return fill the entire tail.
            return 1, max(2 * k + 1, (first - 1) * max_length)

        while True:
            tick()
            for backward in (False, True):
                tick()
                if backward:
                    r = advance(r, True)
                else:
                    f = advance(f, False)
                if not f or not r:
                    return 0, None
                t += 1
                if not f.isdisjoint(r):
                    recent = True
                    first = first or t
                    g = gcd(g, t)
                    if g == 1:
                        return primitive(t)

            age += 1
            if (f, r) == mark:
                # Exact Brent recurrence, not a hash-only comparison.
                # All future intersection tests repeat with period 2*age.
                if not recent:
                    if g:
                        raise ArithmeticError("a positive return did not recur")
                    return 0, None
                p = 2 * age
                g = gcd(g, p)
                if g == 1:
                    # At least one hit in the repeated segment also occurs
                    # p steps later, so finite generators suffice here too.
                    return primitive(t + p)
                return g, None
            if age == power:
                mark = (f, r)
                power *= 2
                age = 0
                recent = False

    # Try a cheap recurrent root before sweeping possibly transient roots.
    # The affine test only selects a probe; it never decides the conjecture.
    probe_root = probe_result = None
    outer_deadline = deadline
    deadline = min(deadline, time.monotonic() + 12)
    try:
        for step in range(1, q // 2 + 1):
            tick()
            for d in range(1, k + 1):
                tick()
                z = (d * step) % q
                if min(z, q - z) < k + 1 - d:
                    break
            else:
                block = 0
                for i in range(k):
                    tick()
                    row = 0
                    for j in range(m):
                        tick()
                        row |= 1 << ((i * step) % q + j * q)
                    block = (block << w) | row
                probe_root = block
                probe_result = period(block)
                record[3] = step
                if probe_result[0] == 1:
                    return probe_result[1], None
                break
    except (SpaceLimit, TimeLimit):
        pass  # An incomplete optional probe gives no mathematical result.
    finally:
        deadline = outer_deadline

    modulus = 1
    for root in roots():
        tick()
        if root == probe_root and probe_result is not None:
            g, cutoff = probe_result
        else:
            g, cutoff = period(root)
        record[2] += 1
        if g == 1:
            return cutoff, None
        if g:
            modulus = modulus // gcd(modulus, g) * g
            if modulus.bit_length() > 2048:
                raise SpaceLimit

    # For n>2k, precisely the potentially constraining distances are
    # covered by the length-k windows and their one-row extensions across
    # the cut. Thus cyclic labelings are exactly closed walks of length n.
    # Every normalized labeling has a swept root. Each such root either
    # has no positive returns or has all returns divisible by its g>1.
    # Strict eventual quantifier: one bad order would not refute anything.
    return None, modulus


def verify(k, m, modulus, record):
    # Independent verifier: extend actual tuples of integer labels on a
    # path, then test the omitted cyclic inequalities at the cut. No packed
    # blocks, graph transitions, period results, or roots are reused.
    b = m * (((k + 1) * (k + 1) + 1) // 2)

    def next_rows(history, force_zero=False):
        allowed = []
        for x in range(b + 1):
            tick()
            for d, old in enumerate(reversed(history), 1):
                tick()
                if any(abs(x - y) < k + 1 - d for y in old):
                    break
            else:
                allowed.append(x)

        def choose(start, partial):
            tick()
            if len(partial) == m:
                yield partial
                return
            for j in range(start, len(allowed)):
                tick()
                x = allowed[j]
                if force_zero and not partial and x != 0:
                    break
                if partial and x - partial[-1] < k + 1:
                    continue
                if b - x < (m - len(partial) - 1) * (k + 1):
                    break
                yield from choose(j + 1, partial + (x,))

        yield from choose(0, ())

    def prefixes(path):
        tick()
        if len(path) == k:
            yield path
            return
        for row in next_rows(path, not path):
            tick()
            yield from prefixes(path + (row,))

    def extend(suffixes):
        result = set()
        for tail in suffixes:
            tick()
            for row in next_rows(tail):
                tick()
                result.add(tail[1:] + (row,))
                if len(result) > FRONTIER_CAP:
                    raise SpaceLimit
        return result

    def closes(head, tails, n):
        for tail in tails:
            tick()
            valid = True
            for i, a in enumerate(head):
                tick()
                for j, c in enumerate(tail):
                    tick()
                    delta = n - k + j - i
                    need = k + 1 - min(delta, n - delta)
                    if need > 0 and any(abs(x - y) < need for x in a for y in c):
                        valid = False
                        break
                if not valid:
                    break
            if valid:
                return True
        return False

    def excludes_progression(head):
        # A cyclic predecessor would also extend the reversed head.
        if next(next_rows(head[::-1]), None) is None:
            return True
        tails = {head}
        n = k
        while n < 2 * k + 1:
            tick()
            tails = extend(tails)
            if not tails:
                return True
            n += 1

        mark, origin, power = tails, n, 1
        while True:
            tick()
            if (n - 1) % modulus == 0 and closes(head, tails, n):
                return False
            tails = extend(tails)
            n += 1
            if not tails:
                return True
            if tails == mark:
                # For n>2k all linear inequalities already hold; the only
                # new ones at closure use distance k+i-j across the cut,
                # independent of n. A recurrent suffix phase can coincide
                # with 1 mod modulus exactly by the following gcd test.
                span = n - origin
                common = gcd(span, modulus)
                for j in range(span):
                    tick()
                    if (n - 1) % common == 0 and closes(head, tails, n):
                        return False
                    if j + 1 < span:
                        tails = extend(tails)
                        n += 1
                return True
            if n - origin == power:
                mark, origin, power = tails, n, 2 * power

    for head in prefixes(()):
        tick()
        if not excludes_progression(head):
            raise ArithmeticError("direct cyclic inequalities contradict the candidate")
        record[4] += 1


def main():
    global deadline
    bounds, sweeps = [], []
    witness = None
    status = "none_found"
    note = "No independently verified infinite family of failing orders was found."
    try:
        for k, m in cases():
            now = time.monotonic()
            if now >= STOP:
                break
            deadline = min(STOP, now + (95 if (k, m) in SEEDS else 30))
            record = [k, m, 0, 0, 0, "search"]
            sweeps.append(record)
            try:
                cutoff, modulus = search_pair(k, m, record)
                if cutoff is not None:
                    bounds.append([k, m, cutoff])
                    record[5] = "eventual bound proved"
                    continue
                record[5] = "independent verification"
                deadline = STOP
                verify(k, m, modulus, record)
                record[5] = "progression verified"
                witness = {
                    "k": k, "m": m, "B": m * base(k),
                    "failing_orders": {
                        "n_at_least": 2 * k + 1,
                        "modulus": modulus, "residue": 1 % modulus
                    }
                }
                status = "counterexample"
                note = "Direct cyclic inequality verification excludes every order in the stated infinite progression."
                break
            except TimeLimit:
                record[5] += ": time limit"
            except SpaceLimit:
                record[5] += ": space limit"
    except Exception as exc:
        status = "error"
        witness = None
        note = "Search error: " + type(exc).__name__ + ": " + str(exc) + "."

    compact = lambda x: json.dumps(x, separators=(",", ":"))
    checked = (
        "Proved bounds [k,m,N] for every n>=N: " + compact(bounds)
        + "; runs [k,m,completed initial roots,completed affine probe step "
          "(0=none),independently verified initial prefixes,outcome]: "
        + compact(sweeps)
        + "; initial roots/prefixes are in lexicographic order of sorted rows, "
          "with zero in the first row; unfinished computations are excluded."
    )
    print(compact({"status": status, "checked": checked, "witness": witness, "note": note}))


if __name__ == "__main__":
    main()
```
