```python
from collections import Counter, defaultdict
from functools import cache
from itertools import product
from math import prod
from operator import itemgetter

import numpy as np


def half_shapes(lam, a, m):
    """Possible positive deviations from a in an interlacing row of length m."""
    r = len(lam) - m
    top = tuple(x - a for x in lam)
    required = sum(x > 0 for x in top[r:])
    groups = defaultdict(list)

    def visit(p, s):
        i = len(p)
        if i >= required:
            groups[i, s].append(p)
        if i < m:
            # After r interlacings, top[i] >= deviation[i] >= top[i+r].
            hi = min(top[i], p[-1]) if p else top[i]
            for x in range(max(1, top[i + r]), hi + 1):
                visit(p + (x,), s + x)

    visit((), 0)
    return groups


def row_plan(bins, bits):
    # Group equal weights, then use Horner's rule for the common factor 1+t.
    by_ones = defaultdict(list)
    for powers, indices in bins.items():
        pick = indices[0] if len(indices) == 1 else itemgetter(*indices)
        shifts = tuple((e if e % 2 else -e) * bits for e in powers if e != 1)
        by_ones[powers.count(1)].append((pick, shifts))
    return sorted(by_ones.items(), reverse=True)


def half_links(upper, lower, bits):
    lookup = {
        p: (key, i, tuple(Counter(p).items()))
        for key, shapes in lower.items()
        for i, p in enumerate(shapes)
    }
    links = {}
    for key, shapes in upper.items():
        blocks = {}
        for i, p in enumerate(shapes):
            pc = Counter(p)
            bins = defaultdict(lambda: defaultdict(list))
            ranges = [range(lo, hi + 1) for hi, lo in zip(p, p[1:] + (0,))]
            for raw in product(*ranges):
                q = raw[:-1] if raw and raw[-1] == 0 else raw
                entry = lookup.get(q)
                if entry is None:
                    continue
                qkey, j, counts = entry
                powers = tuple(sorted(e for v, e in counts if e == pc[v] + 1))
                bins[qkey][powers].append(j)
            for qkey, weights in bins.items():
                if qkey not in blocks:
                    blocks[qkey] = [()] * len(shapes)
                blocks[qkey][i] = row_plan(weights, bits)
        links[key] = blocks
    return links


def apply_block(block, source, bits):
    result = []
    for row in block:
        total = last = 0
        for ones, terms in row:
            for _ in range(last - ones):
                total += total << bits
            for pick, shifts in terms:
                v = source[pick] if isinstance(pick, int) else sum(pick(source))
                for shift in shifts:
                    if shift > 0:
                        v += v << shift
                    else:
                        v -= v << -shift
                total += v
            last = ones
        for _ in range(last):
            total += total << bits
        result.append(total)
    return result


class PackedRows:
    """Independent residues mod t^(k+1), evaluated at t=2^bits, in integer lanes."""

    def __init__(self, digit_bytes, k, n, largest):
        self.bits = 8 * digit_bytes
        self.payload = (k + 1) * digit_bytes
        # Between reductions each lane sums at most (largest+1)^n terms.
        # Each term multiplies a residue by factors of total degree <= n-1
        # and coefficient 1-norm <= 2^(n-1). Leave a sign guard as well.
        guard_bits = ((largest + 1) ** n).bit_length() + n + 2
        self.width = self.payload + (n - 1) * digit_bytes + (guard_bits + 7) // 8
        self.dtype = np.dtype(f"V{self.width}")

    @cache
    def masks(self, count):
        w, p = self.width, self.payload
        bias = int.from_bytes((bytes(w - 1) + b"\x80") * count, "little")
        mask = int.from_bytes((b"\xff" * p + bytes(w - p)) * count, "little")
        return bias, mask

    def reduce(self, rows, cols):
        bias, mask = self.masks(cols)
        # Bias makes every signed lane nonnegative before its low bits are read.
        return [(v + bias) & mask for v in rows]

    def transpose(self, rows, cols):
        size = self.width * cols
        buf = b"".join(v.to_bytes(size, "little") for v in rows)
        arr = np.frombuffer(buf, self.dtype).reshape(len(rows), cols)
        return [int.from_bytes(r.tobytes(), "little") for r in arr.T.copy()]


def advance(m, lower, upper, prev, pack):
    links = half_links(upper, lower, pack.bits)
    curr = {}
    for (h, s), high in upper.items():
        # A row of sum m*a has positive and negative halves of equal mass s.
        # Negate and reverse the negative half so both halves use the same links.
        # The remaining m-h-l entries equal a. Reflection exchanges the halves.
        dest = {
            l: [0] * len(upper[l, s])
            for l in range(h, m - h + 1)
            if (l, s) in upper
        }
        low_lengths = {d for l in dest for d in (l, l - 1) if d >= 0}
        for (c, u), left in links[h, s].items():
            for d in low_lengths:
                src = prev.get((c, d, u))
                if src is None:
                    continue
                targets = [
                    (l, links[l, s][d, u])
                    for l in (d, d + 1)
                    if l in dest and (d, u) in links[l, s]
                ]
                if not targets:
                    continue
                nd = len(lower[d, u])
                mid = apply_block(left, src, pack.bits)
                mid = pack.transpose(pack.reduce(mid, nd), nd)
                for l, right in targets:
                    vals = apply_block(right, mid, pack.bits)
                    if h == c + 1 and l == d + 1:
                        # The lower row has one more copy of the central value.
                        e = m - 1 - c - d
                        shift = pack.bits * e
                        if e % 2:
                            vals = [v + (v << shift) for v in vals]
                        else:
                            vals = [v - (v << shift) for v in vals]
                    dest[l] = [x + y for x, y in zip(dest[l], vals)]

        for l, vals in dest.items():
            vals = pack.reduce(vals, len(high))
            if any(vals):
                curr[l, h, s] = vals
                if l != h:
                    curr[h, l, s] = pack.transpose(vals, len(high))
    return curr


def main():
    n = 12
    lam = tuple(2 * (n - 1 - i) for i in range(n))
    alpha = (11,) * n
    k = 30

    gaps = tuple(x - y for x, y in zip(lam, lam[1:]))
    length_ok = len(lam) == n
    parts_ok = all(type(x) is int and x >= 0 for x in lam)
    gaps_ok = all(g >= 2 for g in gaps)
    index_ok = len(alpha) == n and all(type(x) is int and x >= 0 for x in (*alpha, k))
    print("number of x variables:", n, "lambda:", lam)
    print("length equals n:", length_ok, "nonnegative integer parts:", parts_ok)
    print("successive gaps:", gaps, "all at least 2:", gaps_ok)
    print("alpha:", alpha, "k:", k, "valid monomial index:", index_ok)
    if not (length_ok and parts_ok and gaps_ok and index_ok):
        print("VERDICT: DOES-NOT-REFUTE")
        return

    pairs = [(i, j) for i in range(n) for j in range(i + 1, n)]
    print("x degree:", sum(lam), "requested x degree:", sum(alpha),
          "t degree bound:", len(pairs))
    if sum(alpha) != sum(lam) or k > len(pairs):
        print("requested coefficient: 0")
        print("VERDICT: DOES-NOT-REFUTE")
        return

    # Use the finite-variable Hall-Littlewood branching identity for the
    # symmetrization in the question. The usual P normalization divides by
    # the t-factorials of part multiplicities (including zeros); at THIS top
    # row every multiplicity is 1, so that divisor is exactly 1.
    #
    # For an upper row L of length m, branch to interlacing rows M of length
    # m-1, with x_m exponent |L|-|M|. The edge weight after substitution is
    # prod_j (1-(-t)^e), for e=mult_M(j)=mult_L(j)+1, j>0.
    # Including j=0 in this test changes nothing: interlacing prevents the
    # shorter row from gaining a zero. The empty row has polynomial 1.
    # Thus the computation is integral, including at intermediate repeated parts.
    print("top normalization: 1; branching weights are in Z[t]")
    a = alpha[0]
    assert alpha == (a,) * n and lam == tuple(2 * a - x for x in reversed(lam))

    # At t=0 every edge has weight 1. Even without the content restriction,
    # the path count is s_lam(1^n), given by the Weyl dimension product.
    # Each path has at most sum_m(m-1) factors, of coefficient 1-norm 2 each.
    num = prod(lam[i] - lam[j] + j - i for i, j in pairs)
    den = prod(j - i for i, j in pairs)
    dim, remainder = divmod(num, den)
    assert remainder == 0
    bound = dim << len(pairs)
    digit_bytes = ((2 * bound).bit_length() + 7) // 8
    pack = PackedRows(digit_bytes, k, n, lam[0])
    print("unrestricted path count:", dim, "absolute coefficient bound:", bound)

    lower = half_shapes(lam, a, 0)
    prev = {(0, 0, 0): [1]}
    for m in range(1, n + 1):
        upper = half_shapes(lam, a, m)
        prev = advance(m, lower, upper, prev, pack)
        lower = upper

    p = tuple(x - a for x in lam if x > a)
    value, = prev[len(p), len(p), sum(p)]
    base = 1 << pack.bits
    coefficients = []
    for _ in range(k + 1):
        digit = value % base
        if digit >= base // 2:
            digit -= base
        assert abs(digit) <= bound
        coefficients.append(digit)
        value = (value - digit) // base

    print("coefficients of x^alpha at t degrees 0 through", k, ":", coefficients)
    print("requested coefficient:", coefficients[k])
    print("VERDICT: REFUTES" if coefficients[k] < 0 else "VERDICT: DOES-NOT-REFUTE")


if __name__ == "__main__":
    main()
```
