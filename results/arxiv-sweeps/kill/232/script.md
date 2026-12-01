```python
import time

START = time.monotonic()
SEARCH_END = START + 875
VERIFY_END = START + 892

import json
from functools import lru_cache
from itertools import combinations


deadline = SEARCH_END


class TimedOut(Exception):
    pass


def tick():
    if time.monotonic() >= deadline:
        raise TimedOut


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


# Bit j-1 is set iff s_j = -1. Strict reading: ordered strings, exact
# degrees, no quotient by reversal or global negation. The matrix statement
# is equivalent to the absence claim, not an additional hypothesis.
def definition(k, word):
    """Independent coefficient-by-coefficient implementation of D_0,...,D_m."""
    require(type(k) is int and k >= 4, "K outside the conjecture")
    n = (1 << k) - 2
    require(type(word) is int and 0 <= word < (1 << n), "invalid sign word")
    older, prev = [1], [1]
    for i in range(n):
        tick()
        s = 1 - 2 * ((word >> i) & 1)
        cur = prev.copy()
        if len(older) == len(prev):
            cur.append(0)
        for j, c in enumerate(older):
            if (j & 31) == 0:
                tick()
            cur[j + 1] += s * c
        older, prev = prev, cur
    while prev[-1] == 0:
        tick()
        prev.pop()
    return prev


def image(directions, coordinates):
    value = 0
    while coordinates:
        tick()
        bit = coordinates & -coordinates
        value ^= directions[bit.bit_length() - 1]
        coordinates ^= bit
    return value


def affine_solution(constant, columns):
    """Solve constant XOR sum(t_i * columns[i]) = 0 over GF(2)."""
    pivots, kernel = {}, []
    for i, value in enumerate(columns):
        tick()
        coords = 1 << i
        while value:
            tick()
            p = value.bit_length()
            if p not in pivots:
                pivots[p] = value, coords
                break
            v, c = pivots[p]
            value ^= v
            coords ^= c
        else:
            kernel.append(coords)
    origin = 0
    while constant:
        tick()
        row = pivots.get(constant.bit_length())
        if row is None:
            return None
        constant ^= row[0]
        origin ^= row[1]
    return origin, kernel


def translate(origin, directions, solution):
    offset, kernel = solution
    out = []
    for v in kernel:
        tick()
        out.append(image(directions, v))
    return origin ^ image(directions, offset), out


def gray(origin, directions):
    """Stream an affine space without storing its points."""
    word = origin
    for i in range(1 << len(directions)):
        tick()
        if i:
            word ^= directions[(i & -i).bit_length() - 1]
        yield word


def make_oracle(k, audit):
    m = (1 << k) - 1
    n, h = m - 1, m // 2
    cap = 2 if audit else 3
    lanes = ((1 << (8 * (h - cap))) - 1) // 255

    if audit:
        # For an undercount, redo the exhaustive search for the narrower
        # predicate using actual coefficient lists, not packed evaluation.
        @lru_cache(maxsize=2048)
        def data(word):
            poly = definition(k, word)
            high = 0
            for i in range(len(poly) - 1, cap, -1):
                tick()
                high = (high << 8) | (poly[i] & 255)
            return high, len(poly) - 1
    else:
        # Every coefficient is a signed sum over subsets of n edges, hence
        # has absolute value <= 2^n <= B/4. Evaluating at B is lossless.
        # Biasing each digit by B/2 recovers the low byte of every signed
        # coefficient without a borrow from an adjacent digit.
        width = (m + 8) // 8
        w = 8 * width
        B = 1 << w
        bias = (B // 2) * (((1 << (w * (h + 1))) - 1) // (B - 1))
        size = width * (h + 1)
        cut2, cut3, cut4 = (1 << (j * w - 1) for j in (2, 3, 4))

        @lru_cache(maxsize=2048)
        def data(word):
            a = b = 1
            for i in range(n):
                if (i & 15) == 0:
                    tick()
                term = a << w
                a, b = b, b - term if word & 1 else b + term
                word >>= 1
            mag = abs(b)
            # The terms below B^j have absolute sum < B^j/2. The
            # remaining part, if nonzero, is a nonzero multiple of B^j.
            degree_class = 4 if mag >= cut4 else 3 if mag >= cut3 else (
                2 if mag >= cut2 else 1
            )
            digits = (b + bias).to_bytes(size, "little")
            high = int.from_bytes(digits[(cap + 1) * width::width], "little")
            return high, degree_class

    def layer(word, bit):
        return (data(word)[0] >> bit) & lanes

    return data, layer, h - cap


def blocks(k, audit=False):
    """Emit disjoint resolution blocks: (number of strings, degree, word).

    A nonsingleton block excludes both requested degrees in the main search,
    or excludes degree 2 in the independent undercount audit.
    """
    m = (1 << k) - 1
    n, h = m - 1, m // 2
    data, layer, nhigh = make_oracle(k, audit)

    def visit(a, ds, bit):
        tick()
        d = len(ds)
        if d <= 8 or bit > 5:
            for word in gray(a, ds):
                tick()
                yield 1, data(word)[1], word
            return

        # Inside a fixed mirror-parity class, reflected matchings either
        # cancel or give twice one sign character; self-reflected matchings
        # are constant. On ANY affine subspace of this class, an r-fold
        # difference of a sign character is divisible by 2^r. Thus positive
        # order r differences of D_m are divisible by 2^(r+1).
        #
        # All coefficients being tested here already vanish modulo 2^bit.
        # Consequently their next bits, as Boolean functions, have algebraic
        # degree <= bit-1: the order-bit and higher differences vanish.
        order = bit - 1
        if order == 4 and d > 24:
            # Bound the interpolation workspace before a quartic pass.
            split = d - 1
        else:
            const = layer(a, bit)
            linear = []
            anf = {0: const}
            for i, direction in enumerate(ds):
                tick()
                c = layer(a ^ direction, bit) ^ const
                linear.append(c)
                anf[1 << i] = c

            span = {}
            weights = [0] * d
            for r in range(2, order + 1):
                tick()
                for indices in combinations(range(d), r):
                    tick()
                    word, mask = a, 0
                    for i in indices:  # At most four iterations.
                        word ^= ds[i]
                        mask |= 1 << i
                    c = layer(word, bit) ^ const
                    sub = (mask - 1) & mask
                    while sub:  # At most fourteen proper nonempty submasks.
                        c ^= anf[sub]
                        sub = (sub - 1) & mask
                    if r < order:
                        anf[mask] = c
                    if c:
                        for i in indices:
                            weights[i] += 1
                    while c:
                        tick()
                        p = c.bit_length() - 1
                        if p not in span:
                            span[p] = c
                            break
                        c ^= span[p]
                    if len(span) == nhigh:
                        break
                if len(span) == nhigh:
                    break

            # Project out the span of ALL nonlinear coefficient vectors.
            # The resulting linear equations are necessary, not assumed
            # sufficient. If the span was empty, they are also sufficient
            # for this bit. Full span permits an early interpolation exit.
            pivots = sorted(span, reverse=True)

            def project(v):
                for p in pivots:
                    tick()
                    if (v >> p) & 1:
                        v ^= span[p]
                return v

            cols = []
            for v in linear:
                tick()
                cols.append(project(v))
            sol = affine_solution(project(const), cols)
            if sol is None:
                yield 1 << d, None, None
                return
            newdim = len(sol[1])
            if newdim < d:
                b, es = translate(a, ds, sol)
                yield (1 << d) - (1 << newdim), None, None
                yield from visit(b, es, bit if span else bit + 1)
                return
            if not span:
                yield from visit(a, ds, bit + 1)
                return
            split = max(range(d), key=weights.__getitem__)

        es = ds[:split] + ds[split + 1:]
        yield from visit(a, es, bit)
        yield from visit(a ^ ds[split], es, bit)

    try:
        # Modulo 2 all signs agree. Splitting at the middle vertex gives
        # F_(2h+1) = F_h^2 + 2x F_h F_(h-1) for the all-positive path,
        # so F_(2^K-1) = 1 modulo 2 by induction.
        #
        # Modulo 4 the next coefficient bits are affine in the negative-edge
        # flags: a second difference of a matching sign is divisible by 4.
        # Reflection gives equal columns on paired edges. Solve on one edge
        # per pair, then restore BOTH ordered choices via the pair directions.
        anchor = (1 << n) - 1 if audit else 0
        indices = list(range(h))
        if audit:
            indices.reverse()
        singles, pairs, cols = [], [], []
        c = layer(anchor, 1)
        for i in indices:
            tick()
            v = 1 << i
            singles.append(v)
            pairs.append(v | (1 << (n - 1 - i)))
            cols.append(layer(anchor ^ v, 1) ^ c)
        sol = affine_solution(c, cols)
        if sol is None:
            yield 1 << n, None, None
            return
        a, ds = translate(anchor, singles, sol)
        # With F_j the all-positive continuant mod 2, the i-th full column
        # is C_i=x F_(i-1) F_(m-i-1) (one-based i). Successive differences
        # C_i+C_(i-1)=x^i F_(m-2i), C_0=0, have distinct lowest powers.
        # Thus the full h columns are independent; dropping the low-degree
        # rows leaves at most cap free mirror parities.
        require(len(ds) <= (2 if audit else 3), "unexpected mirror nullity")
        rejected = (1 << n) - (1 << (h + len(ds)))
        if rejected:
            yield rejected, None, None

        roots = []
        for pattern in gray(a, ds):
            tick()
            # The mirror difference argument above makes bit 2 affine.
            c = layer(pattern, 2)
            cols = []
            for v in pairs:
                tick()
                cols.append(layer(pattern ^ v, 2) ^ c)
            sol = affine_solution(c, cols)
            if sol is None:
                yield 1 << h, None, None
                continue
            b, es = translate(pattern, pairs, sol)
            rejected = (1 << h) - (1 << len(es))
            if rejected:
                yield rejected, None, None
            roots.append((b, es))

        # At most eight roots. Try the smallest remaining spaces first.
        roots.sort(key=lambda item: (len(item[1]), item[0]))
        for b, es in roots:
            tick()
            yield from visit(b, es, 3)
    finally:
        data.cache_clear()


def verified_count_witness(k, words, under):
    target = 3 << (k - 1)
    require(len(words) < target if under else len(words) > target,
            "count threshold not crossed")
    masks = []
    for word in sorted(words):
        tick()
        require(len(definition(k, word)) == 3, "degree-2 witness failed")
        masks.append(format(word, "x"))
    if under:
        # Different origin, coordinate order, cutoff, and polynomial oracle.
        # Check the whole domain again, not just the listed positive cases.
        total, again = 0, set()
        for size, degree, word in blocks(k, audit=True):
            tick()
            total += size
            if degree == 2:
                require(word in words and word not in again,
                        "independent exhaustive count disagrees")
                again.add(word)
        require(total == 1 << ((1 << k) - 2) and again == words,
                "independent exhaustive verification incomplete")
    return {
        "K": k,
        "kind": "exhaustive_degree_2_undercount" if under else "degree_2_excess",
        "predicted": target,
        "negative_edge_masks_hex": masks,
        "encoding": "Bit j-1 is set exactly when s_j=-1; omitted high bits are zero."
    }


def main():
    global deadline
    stats = {}
    witness = None
    status = "none_found"
    note = "The scheduled ranges were exhausted without a counterexample."
    verifying = False
    try:
        for k in (7, 8):
            tick()
            n = (1 << k) - 2
            target = 3 << (k - 1)
            words = set()  # Stop at target+1, linear in path length.
            rec = stats[k] = [0, 0, 0, 0]
            for size, degree, word in blocks(k):
                tick()
                rec[0] += 1
                rec[1] += size
                if degree == 3:
                    rec[3] += 1
                    verifying, deadline = True, VERIFY_END
                    poly = definition(k, word)
                    require(len(poly) == 4, "degree-3 witness failed")
                    witness = {
                        "K": k, "negative_edge_mask_hex": format(word, "x"),
                        "encoding": "Bit j-1 is set exactly when s_j=-1.",
                        "D_m_coefficients_ascending": poly
                    }
                    break
                if degree == 2:
                    require(word not in words, "duplicate ordered sign string")
                    words.add(word)
                    rec[2] += 1
                    if len(words) > target:
                        verifying, deadline = True, VERIFY_END
                        witness = verified_count_witness(k, words, False)
                        break
            if witness is not None:
                break
            require(rec[1] == 1 << n, "exhaustive partition has incorrect size")
            if len(words) < target:
                verifying, deadline = True, VERIFY_END
                witness = verified_count_witness(k, words, True)
                break
        if witness is not None:
            status = "counterexample"
            note = "The refutation was independently checked with the defining coefficient recurrence."
    except TimedOut:
        if verifying:
            status = "error"
            witness = None
            note = "Independent verification did not finish within the time budget."
        else:
            note = "The time budget ended without a verified counterexample."
    except Exception as exc:
        status, witness = "error", None
        note = f"The search failed with {type(exc).__name__}: {exc}."

    # The deterministic block prefix specifies exactly which strings were
    # resolved, even when interrupted in the middle of processing a subspace.
    parts = []
    for k, (events, resolved, twos, threes) in stats.items():  # At most two.
        n = (1 << k) - 2
        parts.append(
            f"K={k}, m={n+1}: first {events} blocks emitted by blocks({k},False) "
            f"in program order, resolving {resolved} of {1 << n} ordered strings "
            f"({twos} degree 2, {threes} degree 3)"
        )
    print(json.dumps({"status": status, "checked": "; ".join(parts) or "No blocks resolved",
                      "witness": witness, "note": note}, separators=(",", ":")))


if __name__ == "__main__":
    main()
```
