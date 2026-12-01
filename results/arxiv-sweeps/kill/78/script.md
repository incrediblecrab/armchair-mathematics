```python
import time

START = time.monotonic()
SEARCH_END = START + 865
VERIFY_END = START + 885

import json
from functools import lru_cache


# Strict reading: all integer k, ell >= 3, with no parity restriction.
# Embeddings preserve or reverse the whole label order; there are no shifts.
# No numerical cutoff was published, so exceeding the authors' actual range
# cannot be certified. F <= 36 includes and extends the suggested rectangle.
MAX_F = 36
MAX_CLAUSES = 8192
MAX_PROOF_ITEMS = 100000
popcount = getattr(int, "bit_count", lambda x: bin(x).count("1"))


class TimeUp(Exception):
    pass


class StorageCap(Exception):
    pass


def tick(end):
    if time.monotonic() >= end:
        raise TimeUp


def require(condition, message):
    if not condition:
        raise ValueError(message)


def formula(k, ell):
    return ((2 * k - 1) * (ell - 1)) // 2


def edge(a, b):
    if a > b:
        a, b = b, a
    return 1 << (b * (b - 1) // 2 + a)


def forbidden(n, k, ell, red, end):
    """Separate a complete colouring, returning one copy, not a copy catalogue."""
    pred = [(red >> (b * (b - 1) // 2)) & ((1 << b) - 1) for b in range(n)]

    # paths[d][b] is the bitset of starts of red increasing paths of
    # exactly d edges ending at b. A longer path is not a substitute.
    paths = [None, pred]
    for d in range(2, k):
        tick(end)
        layer = [0] * n
        for b in range(d, n):
            tick(end)
            hbits = pred[b]
            while hbits:
                tick(end)
                h = hbits & -hbits
                layer[b] |= paths[-1][h.bit_length() - 1]
                hbits ^= h
        paths.append(layer)

    for b in range(k - 1, n):
        tick(end)
        starts = pred[b] & paths[-1][b]
        if starts:
            start = starts & -starts
            rev = [b]
            for d in range(k - 1, 1, -1):
                tick(end)
                choices = pred[rev[-1]]
                while choices:
                    tick(end)
                    h = choices & -choices
                    v = h.bit_length() - 1
                    if paths[d - 1][v] & start:
                        rev.append(v)
                        break
                    choices ^= h
                else:
                    raise ValueError("Missing red path predecessor")
            rev.append(start.bit_length() - 1)
            return "M", rev[::-1]

    # On [a,b], L and R keep one longest blue alternating traversal starting
    # at a and b respectively. If its second vertex is the opposite endpoint,
    # deleting the first vertex leaves a traversal of the opposite orientation.
    left = [[None] * n for _ in range(n)]
    right = [[None] * n for _ in range(n)]
    for b in range(n):
        tick(end)
        left[b][b] = right[b][b] = (b,)
        for a in range(b - 1, -1, -1):
            tick(end)
            x, y = left[a][b - 1], right[a + 1][b]
            left[a][b], right[a][b] = x, y
            if not (pred[b] & (1 << a)):
                if len(y) + 1 >= ell:
                    return "A", (a,) + y[:ell - 1]
                if len(x) + 1 >= ell:
                    return "A", (b,) + x[:ell - 1]
                if len(y) + 1 > len(x):
                    left[a][b] = (a,) + y
                if len(x) + 1 > len(y):
                    right[a][b] = (b,) + x
    return None


def solve(n, k, ell, end):
    # Lazy clause learning on actual edge variables. (p,q) denotes a
    # disjunction of positive literals in p and negative literals in q.
    clauses, proof = [], []
    proof_items = 0

    def add(p, q, row):
        nonlocal proof_items
        if len(clauses) >= MAX_CLAUSES or proof_items + len(row) > MAX_PROOF_ITEMS:
            raise StorageCap
        proof_items += len(row)
        clauses.append((p, q))
        proof.append(row)
        return len(clauses) - 1

    # This cheap total assignment already works at (k-1)(ell-1).
    seed = 0
    for b in range(n):
        tick(end)
        for a in range(b - ell + 2):
            tick(end)
            seed |= edge(a, b)

    red = blue = 0
    trail, levels, offsets = [], [0], [0]
    reason = [-1] * (n * (n - 1) // 2)

    def back():
        nonlocal red, blue
        old = levels.pop()
        red &= ~old
        blue &= ~old
        del trail[offsets.pop():]

    def choose():
        fixed = red | blue
        model = red | (seed & ~blue)
        best, cost = -1, n * n + 1
        for i, (p, q) in enumerate(clauses):
            tick(end)
            if (p & red) or (q & blue):
                continue
            free = (p | q) & ~fixed
            if not free:
                return "conflict", i
            if not (free & (free - 1)):
                return "unit", i
            if not ((p & model) or (q & ~model)):
                size = popcount(free)
                if size < cost:
                    best, cost = i, size
        if best >= 0:
            return "split", best

        copy = forbidden(n, k, ell, model, end)
        if copy is None:
            return "model", model
        tag, vs = copy
        mask = edge(vs[0], vs[-1]) if tag == "M" else 0
        for a, b in zip(vs, vs[1:]):
            tick(end)
            mask |= edge(a, b)
        p, q = (0, mask) if tag == "M" else (mask, 0)
        i = add(p, q, [tag] + [v + 1 for v in vs])
        free = mask & ~fixed
        if not free:
            return "conflict", i
        return ("split" if free & (free - 1) else "unit"), i

    while True:
        tick(end)
        action, i = choose()
        if action == "model":
            return "S", i
        p, q = clauses[i]
        if action != "conflict":
            free = (p | q) & ~(red | blue)
            bit = free & -free
            if action == "split":
                offsets.append(len(trail))
                levels.append(0)
            reason[bit.bit_length() - 1] = -1 if action == "split" else i
            trail.append(bit)
            levels[-1] |= bit
            if p & bit:
                red |= bit
            else:
                blue |= bit
            continue

        # A freshly separated conflict need not involve the most recent level.
        while len(levels) > 1 and not (levels[-1] & (p | q)):
            tick(end)
            back()
        root = len(levels) == 1
        chain = ["R", i]
        for bit in reversed(trail):
            tick(end)
            active = levels[-1] & (p | q)
            if not active or (not root and not (active & (active - 1))):
                break
            if active & bit:
                j = reason[bit.bit_length() - 1]
                require(j >= 0, "Attempted resolution on a decision")
                u, v = clauses[j]
                require(((p & v) | (q & u)) == bit, "Invalid resolution pivot")
                p, q = (p | u) & ~bit, (q | v) & ~bit
                chain.append(j)
        if len(chain) > 2:
            add(p, q, chain)
        if not (p | q):
            return "U", proof
        require(not root, "Nonempty root conflict after analysis")
        back()
        while len(levels) > 1 and not (levels[-1] & (p | q)):
            tick(end)
            back()


def verify_colouring(n, k, ell, pairs, end):
    # Independently try to embed each target into the serialized colouring.
    # Cache only identical remaining embedding problems, not embeddings.
    reds = set()
    for a, b in pairs:
        tick(end)
        require(1 <= a < b <= n and (a, b) not in reds, "Invalid red pair")
        reds.add((a, b))

    @lru_cache(maxsize=32768)
    def red_tail(a, b, unused):
        tick(end)
        if not unused:
            return (a, b) in reds
        for v in range(a + 1, b - unused + 1):
            tick(end)
            if (a, v) in reds and red_tail(v, b, unused - 1):
                return True
        return False

    @lru_cache(maxsize=32768)
    def blue_tail(previous, current, unused):
        tick(end)
        if not unused:
            return True
        lo, hi = sorted((previous, current))
        if hi - lo - 1 < unused:
            return False
        # The next vertex must be strictly between the last two. This forces
        # alternating extrema, and excludes every previously used vertex.
        for v in range(lo + 1, hi):
            tick(end)
            if (min(v, current), max(v, current)) not in reds:
                if blue_tail(current, v, unused - 1):
                    return True
        return False

    for a in range(1, n + 1):
        tick(end)
        for b in range(a + 1, n + 1):
            tick(end)
            if (a, b) in reds:
                require(not red_tail(a, b, k - 2), "Verifier found a red cycle")
            else:
                require(not (blue_tail(a, b, ell - 2) or blue_tail(b, a, ell - 2)),
                        "Verifier found a blue alternating path")


def verify_refutation(n, k, ell, proof, end):
    # Rebuild axioms from the ordered target definitions, without using the
    # separator, its masks, or the solver's pivot and assignment information.
    known = []
    for row in proof:
        tick(end)
        tag, data = row[0], row[1:]
        if tag == "R":
            require(len(data) >= 2 and all(0 <= j < len(known) for j in data),
                    "Invalid proof reference")
            clause = known[data[0]]
            for j in data[1:]:
                tick(end)
                other = known[j]
                pivot = None
                for lit in clause:
                    tick(end)
                    if -lit in other:
                        require(pivot is None, "Ambiguous resolution pivot")
                        pivot = lit
                require(pivot is not None, "Missing resolution pivot")
                clause = (clause - {pivot}) | (other - {-pivot})
        else:
            require(tag in ("M", "A"), "Unknown proof axiom")
            require(len(data) == (k if tag == "M" else ell)
                    and len(set(data)) == len(data)
                    and all(1 <= v <= n for v in data), "Invalid injection")
            ordered = sorted(data)
            if tag == "M":
                require(data == ordered, "Cycle labels are not increasing")
                walk = data + data[:1]
            else:
                if data[0] == ordered[-1]:
                    ordered.reverse()
                expected = [ordered[i // 2] if i % 2 == 0 else ordered[-1 - i // 2]
                            for i in range(ell)]
                require(data == expected, "Not a permitted alternating traversal")
                walk = data
            literals = set()
            for a, b in zip(walk, walk[1:]):
                tick(end)
                x = (min(a, b) - 1) * n + max(a, b)
                literals.add(-x if tag == "M" else x)
            clause = frozenset(literals)
        known.append(clause)
    require(known and not known[-1], "Proof does not end in the empty clause")


def search(results):
    jobs = []
    for k in range(3, MAX_F + 1):
        tick(SEARCH_END)
        for ell in range(3, MAX_F + 1):
            tick(SEARCH_END)
            f = formula(k, ell)
            if f > MAX_F:
                break
            jobs.extend(((f - 1, k, ell), (f, k, ell)))
    jobs.sort()  # Fewest edge variables first in each increasing effort tier.
    for seconds in (0.25, 2, 12, 72, 432):
        tick(SEARCH_END)
        for n, k, ell in jobs:
            now = time.monotonic()
            if now >= SEARCH_END:
                raise TimeUp
            key = (n, k, ell)
            if results.get(key) in ("S", "U", "cap"):
                continue
            results[key] = "partial"
            try:
                outcome, payload = solve(n, k, ell, min(SEARCH_END, now + seconds))
            except TimeUp:
                continue
            except StorageCap:
                results[key] = "cap"
                continue

            f = formula(k, ell)
            require(k >= 3 and ell >= 3 and n in (f - 1, f), "Off-domain probe")
            # Avoidance is hereditary under restriction to an ordered subset.
            # Thus SAT at F or UNSAT at F-1, and only those outcomes, refute.
            if (n == f and outcome == "S") or (n == f - 1 and outcome == "U"):
                witness = {"k": k, "ell": ell, "N": n}
                try:
                    if outcome == "S":
                        pairs = []
                        for b in range(n):
                            tick(VERIFY_END)
                            for a in range(b):
                                tick(VERIFY_END)
                                if payload & edge(a, b):
                                    pairs.append([a + 1, b + 1])
                        verify_colouring(n, k, ell, pairs, VERIFY_END)
                        witness.update(red_pairs=pairs, other_pairs="blue")
                        note = "The verified colouring avoids both targets at F."
                    else:
                        verify_refutation(n, k, ell, payload, VERIFY_END)
                        witness.update(
                            proof=payload,
                            format=("M and A list one-based vertices in traversal order; "
                                    "R lists zero-based earlier rows to resolve from left "
                                    "to right on the unique complementary edge literal.")
                        )
                        note = "The verified resolution refutation forces a target at F-1."
                except TimeUp:
                    return "error", None, "Independent verification exceeded its time budget."
                results[key] = outcome
                return "counterexample", witness, note
            results[key] = outcome
    return "none_found", None, "No completed decision refuted the formula."


def main():
    results = {}
    try:
        status, witness, note = search(results)
    except TimeUp:
        status, witness, note = "none_found", None, "The search reached its wall-time cutoff."
    except (ValueError, IndexError, KeyError, TypeError, RuntimeError, MemoryError) as exc:
        status, witness, note = "error", None, f"Search failure ({type(exc).__name__}: {exc})."
    checked = (
        "Probes k/ell@N=result, where S=avoiding colouring, U=unsatisfiable, "
        "partial=time-limited without a verified boundary decision, cap=storage-limited "
        "without a decision; unlisted probes were not started: "
        + ", ".join(f"{k}/{ell}@{n}={r}" for (n, k, ell), r in sorted(results.items()))
    )
    print(json.dumps({"status": status, "checked": checked, "witness": witness,
                      "note": note}, separators=(",", ":")))


if __name__ == "__main__":
    main()
```
