```python
from time import monotonic

START = monotonic()

import json
import sys


class Deadline(Exception):
    pass


def tick(limit):
    if monotonic() >= limit:
        raise Deadline


def make_seed(k, r, n, limit):
    # If old colors [1,m-1], put the new color on [m,k*m-1],
    # then append a translated copy of old. This seeds the search only.
    old = []
    for color in range(1, r + 1):
        tick(limit)
        m = len(old) + 1
        old = old + [color] * ((k - 1) * m) + old
    if len(old) != n - 1:
        raise ValueError("unexpected recursive seed length")
    return [0] + old + [1]  # Dummy index zero; N itself is colored.


def search_ball(k, r, n, seed, radius, limit, record):
    """Search within Hamming distance radius of the endpoint seed."""
    a = k - 1
    colors = seed.copy()
    masks = [0] * (r + 1)
    for v in range(1, n + 1):
        tick(limit)
        masks[colors[v]] |= 1 << v

    def visit(locked, remaining):
        tick(limit)
        record[1] += 1
        for y in range(1, (n - 1) // a + 1):
            tick(limit)
            d = a * y
            mask = masks[colors[y]]
            bad_x = mask & (mask >> d)
            if bad_x:
                x = (bad_x & -bad_x).bit_length() - 1
                break
        else:
            return colors[1:]

        if remaining == 0:
            return None

        # A repair must change at least one of these vertices. Partition
        # repairs by the first one changed; this also handles x == y.
        for v in (x, y, x + d):
            tick(limit)
            bit = 1 << v
            if locked & bit:
                continue
            original = colors[v]
            masks[original] ^= bit
            for c in range(1, r + 1):
                tick(limit)
                if c == original:
                    continue
                masks[c] |= bit
                colors[v] = c
                answer = visit(locked | bit, remaining - 1)
                if answer is not None:
                    return answer
                masks[c] ^= bit
            colors[v] = original
            masks[original] |= bit
            locked |= bit
        return None

    return visit(0, radius)


def search_full(k, r, n, seed, limit, record):
    """Unrestricted endpoint DFS, modulo permutations of unused colors."""
    a = k - 1
    top = n // a
    universe = (1 << (n + 1)) - 2
    colors = [0] * (n + 1)

    # Per color: allowed vertices, assigned vertices, and assigned y
    # encoded at bit a*y and its reflection n-a*y (when a*y <= n).
    rows = [(universe, 0, 0, 0)] * (r + 1)
    # Within each residue mod a, store assigned quotients and reflections.
    lanes = [[(0, 0)] * a for _ in range(r + 1)]

    def visit(left):
        tick(limit)
        record[1] += 1
        if not left:
            return colors[1:]

        one = two = three = four = 0
        for c in range(1, r + 1):
            tick(limit)
            m = rows[c][0]
            four |= three & m
            three |= two & m
            two |= one & m
            one |= m
        if left & ~one:
            return None

        pool = (left & ~two) or (left & ~three) or (left & ~four) or left
        bit = pool & -pool
        v = bit.bit_length() - 1
        q, h = divmod(v, a)
        d = a * v
        dil_bit = (1 << d) if d <= n else 0
        rev_bit = (1 << (n - d)) if d <= n else 0

        # x == y gives a two-vertex constraint between v and k*v.
        pair = (1 << (k * v)) if k * v <= n else 0
        if v % k == 0:
            pair |= 1 << (v // k)

        tried_empty = False
        for offset in range(r):
            tick(limit)
            c = 1 + (seed[v] - 1 + offset) % r
            previous = rows[c]
            allowed, assigned, dilated, reflected = previous
            if not (allowed & bit):
                continue
            if not assigned:
                if tried_empty:
                    continue
                tried_empty = True

            lane = lanes[c][h]
            forward, backward = lane

            # With v as x or z and an assigned y, forbid the other endpoint.
            banned = pair | (dilated << v) | (reflected >> (n - v))
            # With both endpoints assigned, forbid their positive difference
            # divided by a, but only when their residues agree.
            banned |= (forward >> q) | (backward >> (top - q))
            # With v as y, translate assigned endpoints in both directions.
            if d <= n:
                banned |= (assigned << d) | (assigned >> d)

            rows[c] = (allowed & ~banned, assigned | bit,
                       dilated | dil_bit, reflected | rev_bit)
            lanes[c][h] = (forward | (1 << q), backward | (1 << (top - q)))
            colors[v] = c
            answer = visit(left ^ bit)
            if answer is not None:
                return answer
            rows[c] = previous
            lanes[c][h] = lane
        return None

    return visit(universe)


def verify(k, r, n, colors, limit):
    # Independent scalar check from the definition, enumerating by z.
    # Strict reading: "map to" does not require surjectivity, and x=y
    # is allowed. No coloring shorter than the endpoint is a witness.
    tick(limit)
    if type(k) is not int or type(r) is not int or k < 3 or r < 4:
        raise ValueError("candidate parameters outside the conjecture")
    if len(colors) != n or k * n != (k - 1) * (k + 1) ** r + 1:
        raise ValueError("candidate does not cover the predicted endpoint")
    for c in colors:
        tick(limit)
        if type(c) is not int or not 1 <= c <= r:
            raise ValueError("candidate uses an invalid color")
    for z in range(1, n + 1):
        tick(limit)
        for y in range(1, (z - 1) // (k - 1) + 1):
            tick(limit)
            x = z - (k - 1) * y
            if colors[x - 1] == colors[y - 1] == colors[z - 1]:
                raise ValueError(f"verification found monochromatic ({x},{y},{z})")


def search(records):
    # The stated lower bound excludes T_k(r) < N, so it suffices to
    # search for an avoiding coloring of the entire interval [1,N].
    # Each endpoint gets time even if the cheaper DFS is not exhausted.
    r = 4
    for k, cutoff in ((3, 420), (4, 690), (5, 875)):
        end = START + cutoff
        if monotonic() >= end:
            continue
        n, remainder = divmod((k - 1) * (k + 1) ** r + 1, k)
        if remainder:
            raise ArithmeticError("nonintegral predicted endpoint")
        seed = make_seed(k, r, n, end)
        short = min(end, monotonic() + 12)
        for radius in (2, 4, 8, None):
            limit = end if radius is None else short
            if monotonic() >= limit:
                continue
            mode = ("full DFS modulo unused-color permutations" if radius is None
                    else f"seed Hamming distance <= {radius}")
            record = [f"k={k}, r={r}, [1,{n}], {mode}", 0, "interrupted"]
            records.append(record)
            try:
                if radius is None:
                    answer = search_full(k, r, n, seed, limit, record)
                else:
                    answer = search_ball(k, r, n, seed, radius, limit, record)
            except Deadline:
                record[2] = "time-limited prefix"
                continue
            if answer is None:
                record[2] = "exhausted"
                continue
            record[2] = "stopped at candidate"
            verify(k, r, n, answer, START + 890)
            return {"k": k, "r": r, "N": n, "colors_1_through_N": answer}
    return None


def main():
    records = []
    witness = None
    try:
        sys.setrecursionlimit(max(sys.getrecursionlimit(), 2000))
        witness = search(records)
        if witness is None:
            status = "none_found"
            note = "No avoiding endpoint coloring was found in the reported searches."
        else:
            status = "counterexample"
            note = "The independently verified coloring avoids every required triple through the predicted endpoint, so the threshold is larger."
    except Deadline:
        status = "error"
        note = "The deadline interrupted setup or independent verification."
    except Exception as exc:
        status = "error"
        note = f"Computation failed with {type(exc).__name__}: {exc}."

    checked = "; ".join(f"{label}: {count} node entries ({state})"
                        for label, count, state in records)
    print(json.dumps({"status": status, "checked": checked or "No search nodes entered",
                      "witness": witness, "note": note}))


if __name__ == "__main__":
    main()
```
