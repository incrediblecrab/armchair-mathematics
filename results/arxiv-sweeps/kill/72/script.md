```python
import itertools
import json
import time

# Only the wall-clock guards use floating point.
END = time.monotonic() + 870
MAX_C = 512
MAX_R = 24
WINDOW_STEPS = 524288
SAMPLE_BITS = 1000000

# Strict quantifiers: S must be fixed, K may depend on S, and finitely many
# exceptional c are allowed. No finite preperiod, ratio, or fit is a refutation.
# The finite search prioritizes triples; the certificate checker proves a claim
# for infinitely many c, not just for the triples and c used to learn a pattern.


class FinishedTime(Exception):
    pass


class SliceExpired(Exception):
    pass


class NotCertified(Exception):
    pass


def tick(limit=END):
    now = time.monotonic()
    if now >= END:
        raise FinishedTime
    if now >= limit:
        raise SliceExpired


def need(condition):
    if not condition:
        raise NotCertified


def triples():
    return itertools.combinations(range(1, 13), 3)


def orbit(s, c):
    """Brent on exact c-bit windows, starting at w[0:c], not in prehistory."""
    taps = sum(1 << (i - 1) for i in (*s, c))
    mask = (1 << c) - 1

    def step(v):
        return ((v << 1) & mask) | int(not (v & taps))

    initial = 0
    for _ in range(c):
        tick()
        initial = step(initial)

    slow, fast = initial, step(initial)
    power = period = steps = 1
    while slow != fast:
        tick()
        if steps >= WINDOW_STEPS:
            return None
        if power == period:
            slow, power, period = fast, 2 * power, 0
        fast = step(fast)
        period += 1
        steps += 1

    slow = fast = initial
    for _ in range(period):
        tick()
        fast = step(fast)
    mu = 0
    while slow != fast:
        tick()
        slow, fast = step(slow), step(fast)
        mu += 1
    return mu, period


# Certificate language: lay the word out in rows of c bits. A band has L(t)
# groups of R rows. In group g, a row is a concatenation of q-bit tiles, each
# repeated a + b*t + h*g times. Truncate only the final tile at column c.
# This allows moving boundaries within a quadratic-length transient.
Z = (0, 0, 0)
ONE = (1, 0, 0)
G = (0, 0, 1)


def const(k):
    return (k, 0, 0)


def add(a, b):
    return (a[0] + b[0], a[1] + b[1], a[2] + b[2])


def sub(a, b):
    return (a[0] - b[0], a[1] - b[1], a[2] - b[2])


def subst(f, g):
    return (f[0] + f[2] * g[0], f[1] + f[2] * g[1], f[2] * g[2])


def nat(f):
    return f[2] == 0 and f[0] >= 0 and f[1] >= 0


def throughout(f, length):
    # Minimum over 0 <= g < length(t) occurs at an endpoint.
    return nat(subst(f, Z if f[2] >= 0 else sub(length, ONE)))


# Independent universal verifier. It uses neither the finite cycle finder nor
# the extrapolator. It checks the defining recurrence at EVERY represented bit.
def possible(spans, length, limit):
    """Necessary feasibility test for integer t,g,x; False proves emptiness."""
    # Intersect inclusive x intervals by requiring every lower <= every upper.
    # Eliminate g over the rationals. A spurious feasible answer only rejects
    # a proposed certificate. The remaining one-variable t bounds are integral.
    lower = [G]
    upper = [sub(sub(length, ONE), G)]
    tlo, thi = 0, None

    def constrain(a, b):
        nonlocal tlo, thi
        if b > 0:
            tlo = max(tlo, -(a // b))
        elif b < 0:
            bound = a // -b
            thi = bound if thi is None else min(thi, bound)
        elif a < 0:
            return False
        return thi is None or tlo <= thi

    for lo, _ in spans:
        tick(limit)
        for _, hi in spans:
            a, b, h = sub(hi, lo)
            if h > 0:
                lower.append((a, b, h))
            elif h < 0:
                upper.append((a, b, h))
            elif not constrain(a, b):
                return False
    for a, b, h in lower:
        tick(limit)
        for A, B, H in upper:
            if not constrain(h * A - H * a, h * B - H * b):
                return False
    return True


def forbid(lines, values, length, bounds, limit):
    """Prove that the indicated simultaneous bit values never occur."""
    options = []
    for line, value in zip(lines, values):
        tick(limit)
        choices = [(lo, hi) for bit, lo, hi in line if bit == value]
        if not choices:
            return
        options.append(choices)
    options.sort(key=len)
    spans = list(bounds)

    def visit(i):
        for interval in options[i]:
            tick(limit)
            spans.append(interval)
            if possible(spans, length, limit):
                if i + 1 == len(options):
                    raise NotCertified
                visit(i + 1)
            spans.pop()

    visit(0)


def cells(row, offset, b, c, q, limit):
    # Source column is q*x+b+offset(t). Return its bit on inclusive x spans,
    # ONLY where the source column belongs to this row.
    need(offset[2] == 0 and offset[1] % q == 0)
    k, residue = divmod(b + offset[0], q)
    displacement = (k, offset[1] // q, 0)
    actual_end = ((c[0] + q - 1 - residue) // q, c[1] // q, 0)
    result = []
    start = Z
    for i, (tile, count) in enumerate(row):
        tick(limit)
        end = add(start, count)
        stop = actual_end if i + 1 == len(row) else end
        lo, hi = sub(start, displacement), sub(sub(stop, displacement), ONE)
        bit = (tile >> residue) & 1
        if result and result[-1][0] == bit:
            result[-1] = (bit, result[-1][1], hi)
        else:
            result.append((bit, lo, hi))
        start = end
    return result


def at_group(row, g):
    return [(tile, subst(count, g)) for tile, count in row]


def check_transition(current, previous, length, s, c, q, limit):
    for b in range(q):
        tick(limit)
        output = cells(current, Z, b, c, q, limit)
        inputs = [cells(previous, Z, b, c, q, limit)]  # subtraction by c
        for move in s:
            left = cells(previous, sub(c, const(move)), b, c, q, limit)
            right = cells(current, const(-move), b, c, q, limit)
            inputs.append(left + right)
        for line in inputs:
            forbid([output, line], [1, 1], length, [], limit)
        forbid([output] + inputs, [0] * (1 + len(inputs)), length, [], limit)


def verify(cert, limit):
    s, c = cert["S"], cert["c"]
    q, R, bands = cert["q"], cert["R"], cert["bands"]
    need(s and len(set(s)) == len(s) and min(s) > 0)
    need(c[2] == 0 and c[0] > max(s) and c[1] > 0)
    need(q > 0 and R > 0 and c[1] % q == 0)
    width = ((c[0] + q - 1) // q, c[1] // q, 0)

    # Filling negative indices with zero is exactly equivalent to omitting
    # illegal moves in the all-predecessors-zero definition.
    preceding = [(0, width)]
    for length, rows in bands:
        tick(limit)
        need(nat(sub(length, ONE)) and len(rows) == R)
        for row in rows:
            tick(limit)
            total = Z
            for tile, count in row:
                tick(limit)
                need(0 <= tile < (1 << q) and throughout(sub(count, ONE), length))
                total = add(total, count)
            need(throughout(sub(total, width), length))
            need(throughout(sub(width, total), length))

        check_transition(at_group(rows[0], Z), preceding, ONE, s, c, q, limit)
        if length != ONE:
            check_transition(at_group(rows[0], add(G, ONE)), rows[-1],
                             sub(length, ONE), s, c, q, limit)
        for i in range(1, R):
            tick(limit)
            check_transition(rows[i], rows[i - 1], length, s, c, q, limit)
        preceding = at_group(rows[-1], sub(length, ONE))

    def locate(r):
        need(nat(r) and r[1] % R == 0)
        group = (r[0] // R, r[1] // R, 0)
        for length, rows in bands:
            tick(limit)
            if group[0] < length[0]:
                need(nat(group) and nat(sub(sub(length, ONE), group)))
                return at_group(rows[r[0] % R], group)
            group = sub(group, length)
        raise NotCertified

    (u, h), (v, k) = cert["mismatch_positions"]
    for row_index, col in ((u, h), (v, k)):
        need(nat(row_index) and nat(col) and nat(sub(sub(c, ONE), col)))
    need(u[1] > 0)
    need(nat(sub(sub(v, u), ONE)) or (v == u and nat(sub(sub(k, h), ONE))))
    rows_a = locate(u), locate(add(u, ONE))
    rows_b = locate(v), locate(add(v, ONE))

    def word_pair(rows, col, b):
        return (cells(rows[0], col, b, c, q, limit) +
                cells(rows[1], sub(col, c), b, c, q, limit))

    for b in range(q):
        tick(limit)
        lines = [word_pair(rows_a, h, b), word_pair(rows_b, k, b)]
        if b == 0:
            for bit in (0, 1):
                forbid(lines, [bit, bit], ONE, [(Z, Z)], limit)
        # Compare offsets 1 through c inclusive from each mismatch position.
        bounds = [(const(int(b == 0)), ((c[0] - b) // q, c[1] // q, 0))]
        for bit in (0, 1):
            forbid(lines, [bit, 1 - bit], ONE, bounds, limit)

    # Write a=u*c+h, b'=v*c+k. Equal windows after a,b' give a periodic
    # tail from a+1 by determinism. If ANY period already worked from a or
    # earlier, shifting a,b' forward by a multiple of it would contradict
    # their mismatch. Thus ell=a+1 and ell/c >= u(t) tends to infinity.


# Heuristic certificate discovery below. None of its modeling assumptions is
# trusted by verify(). Failure to fit a template has no mathematical meaning.
def sample_rows(s, c, count, limit):
    need(count * c <= SAMPLE_BITS)
    ring = bytearray(c)
    rows = []
    a, b, d = s
    for _ in range(count):
        tick(limit)
        row = 0
        for j in range(c):
            tick(limit)
            bit = not (ring[j] or ring[(j-a) % c] or
                       ring[(j-b) % c] or ring[(j-d) % c])
            ring[j] = bit
            if bit:
                row |= 1 << j
        rows.append(row)
    return rows


def segment(sample, c, nrows, q, R, limit):
    # Stream groups and retain only bands with a fixed tile signature and
    # affine tile counts. All dimensions of retained trial models are capped.
    bands = []
    n = 0
    signature = base = previous = delta = None
    mask = (1 << q) - 1
    for start in range(0, nrows, R):
        tick(limit)
        sig, values = [], []
        for i in range(R):
            tick(limit)
            bits = sample[start + i]
            tiles = []
            for _ in range(0, c, q):
                tick(limit)
                tile = bits & mask
                bits >>= q
                if tiles and tiles[-1] == tile:
                    values[-1] += 1
                else:
                    tiles.append(tile)
                    values.append(1)
                    need(len(tiles) <= 48 and len(values) <= 384)
            sig.append(tuple(tiles))
        sig, values = tuple(sig), tuple(values)
        if n and sig == signature:
            diff = tuple(a - b for a, b in zip(values, previous))
            if delta is None or diff == delta:
                n, previous, delta = n + 1, values, diff
                continue
        if n:
            bands.append((n, signature, base, delta or (0,) * len(base)))
            need(len(bands) < 40)
        n, signature, base, previous, delta = 1, sig, values, values, None
    bands.append((n, signature, base, delta or (0,) * len(base)))
    return bands


def learn(s, cs, points, samples, q, R, limit):
    models = [segment(sample, c, p[2] + 2, q, R, limit)
              for sample, c, p in zip(samples, cs, points)]
    need(len(models[0]) == len(models[1]) == len(models[2]))
    # Thin the progression so row phases and column residues are constant.
    scale = R * q

    def fit(a, b, c, h=0):
        need(c - b == b - a)
        return (a, (b - a) * scale, h)

    bands = []
    for A, B, C in zip(*models):
        tick(limit)
        need(A[1] == B[1] == C[1] and A[3] == B[3] == C[3])
        length = fit(A[0], B[0], C[0])
        rows, j = [], 0
        for tiles in A[1]:
            row = []
            for tile in tiles:
                tick(limit)
                row.append((tile, fit(A[2][j], B[2][j], C[2][j], A[3][j])))
                j += 1
            rows.append(row)
        bands.append((length, rows))
    u, h, v, k = (fit(*z) for z in zip(*points))
    return {
        "S": s, "c": fit(*cs), "q": q, "R": R, "bands": bands,
        "mismatch_positions": ((u, h), (v, k)),
        "encoding": "t ranges over all nonnegative integers; triples [a,b,h] "
                    "mean a+b*t+h*g (g=0 outside bands). Each band [L,rows] "
                    "emits rows for groups g=0,...,L-1 in order. Each row emits "
                    "[tile,count] runs, q bits per tile, low bit first, clipped "
                    "to c columns. Positions [r,j] mean r*c+j. The two indicated "
                    "positions differ in bit and their next c bits agree."
    }


def try_family(s, cs, points, limit):
    samples = [sample_rows(s, c, p[2] + 2 + MAX_R - 1, limit)
               for c, p in zip(cs, points)]
    step = cs[1] - cs[0]
    for R in range(1, MAX_R + 1):
        tick(limit)
        if (points[1][2] - points[0][2]) % R:
            continue
        for q in range(1, min(32, step) + 1):
            tick(limit)
            if step % q:
                continue
            trial = min(limit, time.monotonic() + 2)
            try:
                cert = learn(s, cs, points, samples, q, R, trial)
                verify(cert, trial)
                return cert
            except (NotCertified, SliceExpired):
                continue
    return None


points_by_s = {}
omitted = {}
last = None


def hunt(lo, hi, limit):
    # For successive c in an AP, look for affine row/column coordinates of
    # mu-1 and mu+period-1, with increasing row index at the first mismatch.
    for end in range(lo, hi + 1):
        tick(limit)
        for s, table in points_by_s.items():
            tick(limit)
            C = table.get(end)
            if C is None or C[0] < 2:
                continue
            for d in range(1, (end - max(s) - 1) // 2 + 1):
                tick(limit)
                B, A = table.get(end - d), table.get(end - 2*d)
                if A is None or B is None or B[0] <= A[0]:
                    continue
                if any(c-b != b-a for a, b, c in zip(A, B, C)):
                    continue
                if not (0 <= B[1]-A[1] <= d and 0 <= B[3]-A[3] <= d):
                    continue
                if B[2]-A[2] < B[0]-A[0]:
                    continue
                try:
                    cert = try_family(s, (end-2*d, end-d, end), (A, B, C),
                                      min(limit, time.monotonic() + 8))
                    if cert is not None:
                        return cert
                except (NotCertified, SliceExpired):
                    pass
    return None


def search():
    global last
    lo = 4
    for hi, seconds in ((64, 8), (128, 16), (256, 45), (MAX_C, 90)):
        for c in range(lo, hi + 1):
            tick()
            for s in triples():
                tick()
                if max(s) >= c:
                    continue
                answer = orbit(s, c)
                if answer is None:
                    omitted[s] = omitted.get(s, 0) | (1 << c)
                else:
                    mu, period = answer
                    if mu:
                        points_by_s.setdefault(s, {})[c] = (
                            *divmod(mu - 1, c), *divmod(mu + period - 1, c))
                last = (c, s)
        try:
            cert = hunt(lo, hi, min(END, time.monotonic() + seconds))
            if cert is not None:
                return cert
        except SliceExpired:
            pass
        lo = hi + 1
    return None


def main():
    witness = None
    status = "none_found"
    try:
        witness = search()
        if witness is None:
            note = "No infinite family with certified unbounded preperiod ratio was found."
        else:
            status = "counterexample"
            note = "The certified least preperiod divided by c grows without bound for this fixed S."
    except FinishedTime:
        note = "The time budget ended without a certified infinite family."
    except KeyboardInterrupt:
        note = "The search was interrupted without a certified infinite family."
    except Exception as exc:
        status = "error"
        note = f"The search stopped on {type(exc).__name__}: {exc}."

    if last is None:
        checked = "No finite orbits completed."
    else:
        checked = ("Exact least preperiod and period for increasing triples S "
                   "from {1,...,12}, max(S)<c, with (c,S) lexicographically "
                   f"at most {last}")
        if omitted:
            # At most 220 masks of at most MAX_C+1 bits, even on timeout.
            checked += "; exclude bit c of each following S-specific hex mask if set: "
            checked += "; ".join(f"{s}:{m:x}" for s, m in omitted.items())
        if witness is not None:
            checked += "; also every integer t>=0 in the verified witness"
    print(json.dumps(dict(status=status, checked=checked, witness=witness, note=note),
                     separators=(",", ":"), allow_nan=False))


if __name__ == "__main__":
    main()
```
