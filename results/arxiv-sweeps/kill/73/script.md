```python
import time

START = time.monotonic()
DEADLINE = START + 875  # Leave time for cleanup, range formatting, and JSON output.

import json
from itertools import combinations
from math import gcd


MAX_C = 1024
WINDOW_CAP = 8192
SAMPLE_CAP = 160000
probe_deadline = DEADLINE
values = {}  # For each S, a contiguous list starting at c = max(S) + 1.


class OutOfTime(Exception):
    pass


class ProbeExpired(Exception):
    pass


class NoFit(Exception):
    pass


def tick():
    now = time.monotonic()
    if now >= DEADLINE:
        raise OutOfTime
    if now >= probe_deadline:
        raise ProbeExpired


def base_prefix(s):
    banned = word = 0
    moves = sum(1 << x for x in s)
    for n in range(MAX_C):
        if not (n & 127):
            tick()
        if not (banned & 1):
            word |= 1 << n
            banned |= moves
        banned >>= 1
    return word, [-1] * 256, moves | 1


def preperiod(s, c, base, slow):
    # Bit 0 is the oldest bit of a forward length-c window. The first
    # window is independent of the added move c.
    prefix, lut, block_moves = base
    first = prefix & ((1 << c) - 1)
    h = min(8, c)
    mask = (1 << h) - 1
    shift = c - h
    a, b, d = (c - x for x in s)

    def step(v):
        # Followers in the old window prohibit these next-block positions.
        ban = (v | (v >> a) | (v >> b) | (v >> d)) & mask
        z = lut[ban]
        if z < 0:
            free = 255 ^ ban
            z = 0
            while free:  # At most eight iterations.
                bit = free & -free
                z |= bit
                free &= ~(bit * block_moves)
            lut[ban] = z
        return (v >> h) | ((z & mask) << shift)

    def finish(i, diff):
        if i == 0:
            return 0
        if not diff:
            raise ArithmeticError("distinct predecessor windows had no mismatch")
        return (i - 1) * h + diff.bit_length()

    # Sampling every h-th window may enlarge the period, but cannot change
    # the answer: the last mismatch against that period is in the h bits
    # dropped just before entry to the sampled cycle. No other period can
    # start before that mismatch (shift both bits far enough by that period).
    seen = {}
    heads = bytearray()
    v = first
    for i in range(WINDOW_CAP + 1):
        if not (i & 63):
            tick()
        j = seen.get(v)
        if j is not None:
            return finish(j, heads[j - 1] ^ heads[-1] if j else 0)
        if i == WINDOW_CAP:
            break
        seen[v] = i
        heads.append(v & mask)
        v = step(v)

    if not slow:
        return None  # Deferred, not counted as checked.
    del seen, heads

    # Constant-space Brent fallback; there is no assumption on cycle length.
    power = lam = 1
    tort, hare = first, step(first)
    while tort != hare:
        tick()
        if power == lam:
            tort, power, lam = hare, power * 2, 0
        hare = step(hare)
        lam += 1
    left = right = first
    for i in range(lam):
        if not (i & 63):
            tick()
        right = step(right)
    i = diff = 0
    while left != right:
        tick()
        diff = (left ^ right) & mask
        left, right = step(left), step(right)
        i += 1
    return finish(i, diff)


def training_word(s, c, ell):
    # Independent scalar recurrence, used only to propose word templates.
    if ell < 1 or ell + c >= SAMPLE_CAP:
        raise NoFit
    moves = s + (c,)
    w = bytearray()
    window = 0
    mask = (1 << c) - 1

    def append():
        nonlocal window
        n = len(w)
        if not (n & 63):
            tick()
        if n >= SAMPLE_CAP:
            raise NoFit
        bit = int(not any(n >= x and w[n - x] for x in moves))
        w.append(bit)
        window = ((window << 1) | bit) & mask

    while len(w) < ell + c:
        append()
    key = window
    append()
    while window != key:
        append()
    period = len(w) - ell - c
    if w[ell - 1] == w[ell - 1 + period]:
        raise ArithmeticError("scalar recurrence disagreed on preperiod minimality")

    length = ((c + period - 1) // period) * period
    row, offset = divmod(ell - 1, length)
    while len(w) < (row + 2) * length:
        append()
    return w, length, row, offset + 1


def signature(sample, q, p, r):
    w, length, _, _ = sample
    start = q * length + r
    initial = last = w[start]
    cuts = []
    for k, pos in enumerate(range(start + p, (q + 1) * length, p), 1):
        if not (k & 63):
            tick()
        bit = w[pos]
        if bit != last:
            cuts.append(k)
            if len(cuts) > 12:
                raise NoFit
            last = bit
    return initial, cuts


def fit_tables(A, B, p, h):
    # For columns j = p*k+r, fit change positions in k as a+b*t+e*(q//h).
    # Fit only; neither interpolation nor the finite samples certify anything.
    def table(q0, q1, middle=False):
        result = []
        for r in range(p):
            tick()
            v, z = signature(A, q0, p, r)
            v1, z1 = signature(B, q1, p, r)
            if v != v1 or len(z) != len(z1):
                raise NoFit
            if middle:
                v2, z2 = signature(A, q0 + h, p, r)
                if v != v2 or len(z) != len(z2):
                    raise NoFit
            else:
                z2 = z
            cuts = []
            for x, y, znext in zip(z, z1, z2):
                e = znext - x
                cuts.append([x - e * (q0 // h), y - x, e])
            result.append([v, cuts])
        return result

    R, R1 = A[2], B[2]
    rows = [table(0, 0)]
    for g in range(h):
        tick()
        q = g or h
        if q + h >= R or q >= R1:
            raise NoFit
        rows.append(table(q, q, True))
    rows.append(table(R, R1))
    rows.append(table(R + 1, R1 + 1))
    return rows


# Independent universal verifier. A constraint (v,a,b,e) denotes
# v+a*t+b*u+e*k >= 0 on integers. Elimination only discards regions
# proved empty; a complexity cap returns "possibly nonempty", never "empty".
def possible(constraints):
    cur = constraints
    for _ in range(3):
        tick()
        pos, neg, keep = [], [], {}

        def put(f):
            key = f[1:]
            div = 0
            for x in key:  # Dimension at most three.
                div = gcd(div, x)
            if not div:
                return f[0] >= 0
            key = tuple(x // div for x in key)
            c = f[0] // div  # Equivalent after rounding on integer points.
            old = keep.get(key)
            if old is None or c < old:
                keep[key] = c
            return True

        for f in cur:
            tick()
            if f[-1] > 0:
                pos.append(f)
            elif f[-1] < 0:
                neg.append(f)
            elif not put(f[:-1]):
                return False
        for lo in pos:
            tick()
            for hi in neg:
                tick()
                # Nonnegative linear combination eliminating the last variable.
                row = tuple(lo[-1] * b - hi[-1] * a
                            for a, b in zip(lo[:-1], hi[:-1]))
                if not put(row):
                    return False
                if len(keep) > 96:
                    return True
        cur = [(c,) + key for key, c in keep.items()]
        if not cur:
            break
    return True


def restrict(ctx, *guards):
    out = ctx + guards
    return out if possible(out) else None


def sub(a, b):
    return tuple(x - y for x, y in zip(a, b))


def plus_const(a, c):
    return (a[0] + c,) + a[1:]


def verify(cert):
    # Strict reading: one fixed S must defeat EVERY eventual modulus and
    # threshold. Verify a whole infinite ray t>=0, not just its fitted points.
    s = cert["S"]
    c0, d = cert["c"]
    l0, dl = cert["L"]
    r0, dr = cert["R"]
    j0, dj = cert["J"]
    p, h, rows = cert["p"], cert["h"], cert["tables"]
    if not s or sorted(set(s)) != s or min(s) <= 0 or c0 <= max(s) or d <= 0:
        return False
    if not (l0 >= c0 and dl >= d and r0 >= 1 and dr > 0):
        return False
    if not (1 <= j0 <= l0 and 0 <= dj <= dl):
        return False
    if p <= 0 or h <= 0 or d % p or dl % p or len(rows) != h + 3:
        return False
    for i, table in enumerate(rows):
        tick()
        if len(table) != p:
            return False
        for bit, cuts in table:
            tick()
            if bit not in (0, 1) or (i == h + 2 and any(e for _, _, e in cuts)):
                return False

    zero = (0, 0, 0, 0)
    T = (0, 1, 0, 0)
    L, R, J = (l0, dl, 0, 0), (r0, dr, 0, 0), (j0, dj, 0, 0)
    moves = [(x, 0) for x in s] + [(c0, d)]

    for g in range(h):
        tick()
        q = (g, 0, h, 0)  # q = h*u+g
        for r in range(p):
            tick()
            j = (r, 0, 0, p)  # j = p*k+r; heap size n = q*L+j
            domain = (T, q, j, plus_const(sub(L, j), -1))

            def cells(ctx, dq, off0, off1):
                # Word bit at row q+dq, column j+off0+off1*t.
                # Callers ensure that these are valid row/column positions.
                qq = plus_const(q, dq)
                gg = (g + dq) % h
                du = (g + dq) // h
                rr = (r + off0) % p
                if off1 % p:
                    raise ArithmeticError("unresolved column residue")
                kk = ((r + off0) // p, off1 // p, 0, 1)
                cases = (
                    (0, (qq, sub(zero, qq))),
                    (1 + gg, (plus_const(qq, -1), plus_const(sub(R, qq), -1))),
                    (h + 1, (sub(qq, R), sub(R, qq))),
                    (h + 2, (plus_const(sub(qq, R), -1),)),
                )
                for idx, guards in cases:
                    tick()
                    rem = restrict(ctx, *guards)
                    if rem is None:
                        continue
                    bit, cuts = rows[idx][rr]
                    for a, b, e in cuts:
                        tick()
                        bound = (a + e * du, b, e, 0)
                        before = restrict(rem, plus_const(sub(bound, kk), -1))
                        if before is not None:
                            yield before, bit
                        rem = restrict(rem, sub(kk, bound))
                        if rem is None:
                            break
                        bit ^= 1
                    if rem is not None:
                        yield rem, bit

            def followers(ctx, move):
                a, b = move
                m = (a, b, 0, 0)
                stay = restrict(ctx, sub(j, m))
                if stay is not None:
                    yield from cells(stay, 0, -a, -b)
                wrap = restrict(ctx, plus_const(sub(m, j), -1))
                if wrap is not None:
                    illegal = restrict(wrap, sub(zero, q))
                    if illegal is not None:
                        yield illegal, 0  # An absent follower cannot prohibit a 1.
                    live = restrict(wrap, plus_const(q, -1))
                    if live is not None:
                        yield from cells(live, -1, l0 - a, dl - b)

            def possibly_all_zero(ctx, i):
                tick()
                if i == len(moves):
                    return True
                for piece, bit in followers(ctx, moves[i]):
                    if not bit and possibly_all_zero(piece, i + 1):
                        return True
                return False

            # Check both directions of the defining outcome recurrence,
            # including n=0. Positive moves then give uniqueness by induction.
            for ctx, bit in cells(domain, 0, 0, 0):
                tick()
                if bit:
                    for move in moves:
                        if any(v for _, v in followers(ctx, move)):
                            return False
                elif possibly_all_zero(ctx, 0):
                    return False

            # Rows q>R repeat identically. On q=R verify equality with the
            # next row for j>=J and inequality at j=J-1, even when J=L.
            last = restrict(domain, sub(q, R), sub(R, q))
            if last is None:
                continue
            delta = sub(j, J)
            for same, guards in (
                (True, (delta,)),
                (False, (plus_const(delta, 1), plus_const(sub(J, j), -1))),
            ):
                region = restrict(last, *guards)
                if region is not None:
                    for piece, bit in cells(region, 0, 0, 0):
                        for _, other in cells(piece, 1, 0, 0):
                            tick()
                            if (bit == other) != same:
                                return False

    # Thus N=R*L+J is an onset for period L but N-1 mismatches its L-shift.
    # Any period from an earlier onset could shift this mismatching pair
    # together into the L-periodic tail, a contradiction. Hence ell=N.
    # Its quadratic coefficient dr*dl is positive; finitely many affine
    # residue functions are O(c), whereas c=c0+d*t is only linear in t.
    return True


def probe(s, c0, d, es):
    global probe_deadline
    probe_deadline = min(DEADLINE, time.monotonic() + 10)
    try:
        A = training_word(s, c0, es[0])
        B = training_word(s, c0 + d, es[1])
        _, l0, r0, j0 = A
        dl, dr, dj = B[1] - l0, B[2] - r0, B[3] - j0
        if dl < d or dr <= 0 or r0 < 3 or not (0 <= dj <= dl):
            return None
        if any(e != (r0 + dr*t) * (l0 + dl*t) + j0 + dj*t
               for t, e in enumerate(es)):
            return None
        for p in range(1, min(l0, 48) + 1):
            tick()
            if d % p or dl % p:
                continue
            for h in range(1, 5):
                tick()
                try:
                    rows = fit_tables(A, B, p, h)
                except NoFit:
                    continue
                cert = dict(S=list(s), c=[c0, d], L=[l0, dl], R=[r0, dr],
                            J=[j0, dj], p=p, h=h, tables=rows)
                if verify(cert):
                    cert["encoding"] = (
                        "For integer t>=0 each pair [a,b] means a+b*t. "
                        "Write n=q*L+j, 0<=j<L. Use table 0 for q=0, "
                        "1+(q mod h) for 0<q<R, h+1 for q=R, h+2 for q>R. "
                        "Select entry j mod p. Its initial bit flips for each "
                        "successive cut [a,b,e] until the first cut with "
                        "j//p < a+b*t+e*(q//h), where evaluation stops. "
                        "The exact preperiod is R*L+J, with tail period L."
                    )
                    return cert
    except (NoFit, ProbeExpired):
        pass
    finally:
        probe_deadline = DEADLINE
    return None


def scan(s, c, v):
    for d in range(1, min(100, (len(v) - 1) // 2) + 1):
        if d == 1 or not (d & 15):
            tick()
        e2, e1, e0 = v[-1], v[-1-d], v[-1-2*d]
        diff = e2 - 2*e1 + e0
        # The template N=R*L+J needs diff=2*dr*dl and dl>=d.
        # This filter limits proof discovery, not the conjecture's domain.
        if diff < 2*d or diff % 2 or len(v) <= 4*d:
            continue
        em1, em2 = v[-1-3*d], v[-1-4*d]
        if e1 - 2*e0 + em1 != diff or e0 - 2*em1 + em2 != diff:
            continue
        c0 = c - 4*d
        if em2 > 3*c0:  # Enough middle rows to fit a row-to-row slope.
            cert = probe(s, c0, d, [em2, em1, e0, e1, e2])
            if cert is not None:
                return cert
    return None


def search():
    # Triples are a search range, not a restriction assumed in a refutation.
    bases = {}
    for slow in (False, True):
        deferred = False
        for c in range(4, MAX_C + 1):
            tick()
            for s in combinations(range(1, min(13, c)), 3):
                tick()
                v = values.setdefault(s, [])
                if s[-1] + len(v) + 1 != c:
                    continue
                if s not in bases:
                    bases[s] = base_prefix(s)
                ell = preperiod(s, c, bases[s], slow)
                if ell is None:
                    deferred = True
                    continue
                v.append(ell)
                cert = scan(s, c, v)
                if cert is not None:
                    return cert
        if not deferred:
            break
    return None


def coverage():
    # At most 220 triples, including on timeout; no scan of the sample values.
    groups = {}
    for s, v in values.items():
        if v:
            groups.setdefault(s[-1] + len(v), []).append(s)
    if not groups:
        return "No completed (S,c) pairs."
    if len(groups) == 1:
        upper, sets = next(iter(groups.items()))
        if len(sets) == 220:
            return ("Exact preperiods for every three-element S in {1,...,12} "
                    "and every integer max(S)<c<=" + str(upper) + ".")
    parts = []
    for upper, sets in sorted(groups.items()):
        names = ",".join("/".join(map(str, s)) for s in sorted(sets))
        parts.append(str(upper) + ": " + names)
    return ("Exact preperiods for every integer max(S)<c<=U for the following "
            "U: triples (unlisted triples unchecked); " + "; ".join(parts) + ".")


if __name__ == "__main__":
    witness = None
    status = "none_found"
    note = "No infinite refutation was certified; finite differences alone cannot exclude a later threshold or a larger modulus."
    try:
        witness = search()
        if witness is not None:
            status = "counterexample"
            note = "The verified word has least preperiod R*L+J, genuinely quadratic on an infinite arithmetic progression."
    except OutOfTime:
        note = "The time budget expired without an infinite refutation being certified."
    except Exception as exc:
        status = "error"
        witness = None
        note = "Search failed with {}: {}.".format(type(exc).__name__, exc)
    print(json.dumps(dict(status=status, checked=coverage(), witness=witness, note=note),
                     separators=(",", ":"), allow_nan=False))
```
