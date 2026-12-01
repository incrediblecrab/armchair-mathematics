```python
from time import monotonic

DEADLINE = monotonic() + 880

import json
from itertools import combinations
from math import comb, gcd


class TimeUp(Exception):
    pass


def tick():
    if monotonic() >= DEADLINE:
        raise TimeUp


def screen(a):
    a1, b, c = a
    r = a1 - 1
    d = r + b
    n = 3 * a1 + 2 * b + c

    # Binary s=3 rank count, expanded in the number r of nonconstant
    # unrestricted rows. For r=0 it reduces to n + binom(b,2).
    rank = (n + comb(d, 2) + r * (d + 1) + (b + 1) * comb(r, 2)
            + 2 * comb(r, 3) + comb(r, 4))

    if r:
        # Kernel words have slopes in {0,4} and constant in {0,3,4,7}.
        kdim = a1 + b + c + 1
    elif b <= 1:
        kdim = n  # Rank n and 2**n distinct words, including zero.
    else:
        # All slopes are even. The middle digit is affine in the b
        # parities; its product with every affine parity is affine only
        # if it is constant. Thus slopes are in {0,4}, constant arbitrary.
        kdim = 3 + b + c
    return rank, kdim


def direct_rank(shifts):
    # For fixed A-column and h, a Gray bit is a Boolean polynomial of
    # degree <=4 in the independent binary message bits m_j. Indeed, bit
    # k of sum(q_j*m_j) is [z**(2**k)] of
    # product_j (1 + m_j*((1+z)**q_j - 1)) over F_2, for k=0,1,2.
    # This degree bound holds on the entire column span. Restriction to
    # inputs of weight <=4 is injective there: evaluation on a subset S
    # gives the sum of the monomial coefficients indexed by subsets of S.
    # Thus column elimination on these messages gives the FULL rank.
    row_shifts = (0,) + shifts  # First row of A is the constant 1.
    n = sum(3 - s for s in row_shifts)
    size = sum(comb(n, k) for k in range(5))
    masks = [bytearray(size) for _ in range(n)]
    lane = 0
    for k in range(5):
        for support in combinations(range(n), k):
            tick()
            for j in support:
                masks[j][lane] = 1
            lane += 1

    # One byte per tested message. Each lane sums at most four terms
    # 2**j * A_i, each <=28, so ordinary addition cannot carry across lanes.
    masks = [int.from_bytes(m, "little") for m in masks]
    ones = int.from_bytes(b"\x01" * size, "little")
    rows = []
    offset = 0
    constant = 0
    for s in row_shifts:
        tick()
        width = 3 - s
        coeff = sum(masks[offset + j] << j for j in range(width))
        if offset == 0:
            constant = coeff
        else:
            rows.append((width, tuple(coeff * (x << s)
                                      for x in range(1 << width))))
        offset += width

    basis = {}  # At most size pivots, each occupying O(size) bytes.
    for index in range(1 << (n - 3)):
        tick()
        q = index
        u = constant
        for width, values in rows:
            tick()
            u += values[q & (len(values) - 1)]
            q >>= width
        lo, mid, hi = u & ones, (u >> 1) & ones, (u >> 2) & ones
        for col in (hi, hi ^ lo, hi ^ mid, hi ^ lo ^ mid):
            tick()
            while col:
                tick()
                pivot = col.bit_length()
                old = basis.get(pivot)
                if old is None:
                    basis[pivot] = col
                    break
                col ^= old
    return len(basis)


def gray_xor_table():
    gray = []
    for u in range(8):
        word = 0
        for h in range(4):
            bit = ((u >> 2) ^ ((h & 1) * u)
                   ^ ((h >> 1) * (u >> 1))) & 1
            word |= bit << h
        gray.append(word)
    inverse = {w: u for u, w in enumerate(gray)}
    return [[inverse[x ^ y] for y in gray] for x in gray]


def passes_affine_probes(c, slopes, shifts, op):
    # Write a ring word as w(x)=c+sum_i slopes[i]*x_i on normalized
    # cyclic coordinates. If Gray(w) stabilizes the code, decoding its
    # XOR with ANY Gray codeword must again give an affine ring word F.
    # Test F(2e_i)=2F(e_i)-F(0) using the constant codeword 1.
    origin = op[c][1]
    for v in slopes:
        tick()
        if op[(c + 2 * v) & 7][1] != (2 * op[(c + v) & 7][1] - origin) & 7:
            return False
    if not slopes:
        return True

    # Now XOR with the first nonconstant row of A. Also test
    # F(2e_0+e_i)=F(2e_0)+F(e_i)-F(0), including i=0.
    z = 1 << shifts[0]
    v0 = slopes[0]
    origin = op[c][0]
    first = op[(c + v0) & 7][z]
    twice = op[(c + 2 * v0) & 7][(2 * z) & 7]
    if twice != (2 * first - origin) & 7:
        return False
    for i, v in enumerate(slopes):
        tick()
        zi = z if i == 0 else 0
        single = op[(c + v) & 7][zi]
        mixed = op[(c + 2 * v0 + v) & 7][(2 * z + zi) & 7]
        if mixed != (twice + single - origin) & 7:
            return False
    return True


def certified_translation(c, slopes, op):
    # The image of w is the coset c + gcd(8,slopes)*Z/8. Check directly
    # whether Gray(w) XOR Gray(f) = Gray(w + sign*f) for EVERY possible
    # entry of w and f, with one sign throughout. This suffices because
    # w + sign*f is a row combination, and translation is an involution.
    step = 8
    for v in slopes:
        tick()
        step = gcd(step, v)
    for sign in (1, -1):
        good = True
        for offset in range(0, 8, step):
            tick()
            u = (c + offset) & 7
            if any(op[u][v] != (u + sign * v) & 7 for v in range(8)):
                good = False
                break
        if good:
            return True
    return False


def direct_kernel_bounds(shifts, op):
    # Since 0 belongs to H, every translation stabilizer belongs to H.
    # Stream each word exactly once: origin and unit-point evaluations
    # recover c and every slope, and the coordinate Gray map is injective.
    n = 3 + sum(3 - s for s in shifts)
    lower = upper = 0
    for message in range(1 << n):
        tick()
        c, q = message & 7, message >> 3
        slopes = []
        for s in shifts:
            tick()
            width = 3 - s
            slopes.append((q & ((1 << width) - 1)) << s)
            q >>= width
        if passes_affine_probes(c, slopes, shifts, op):
            upper += 1
            if certified_translation(c, slopes, op):
                lower += 1
    return lower, upper


def verify(t, pair, expected_rank):
    op = gray_xor_table()
    ranks, dimensions = [], []
    for a, expected_dim in pair:
        tick()
        if (len(a) != 3 or any(type(v) is not int or v < 0 for v in a)
                or a[0] < 1 or 3 * a[0] + 2 * a[1] + a[2] != t + 1):
            raise ValueError("candidate outside the parameter domain")
        shifts = (0,) * (a[0] - 1) + (1,) * a[1] + (2,) * a[2]
        if 4 * (1 << sum(3 - s for s in shifts)) != 1 << t:
            raise ValueError("incorrect Gray length")

        ranks.append(direct_rank(shifts))
        low, high = direct_kernel_bounds(shifts, op)
        if low != high or low != 1 << expected_dim:
            raise ArithmeticError("direct kernel bounds did not certify the dimension")
        dimensions.append(low.bit_length() - 1)

    if ranks != [expected_rank, expected_rank] or dimensions[0] == dimensions[1]:
        raise ArithmeticError("direct invariants did not certify the collision")

    # K(C)={v:C+v=C} is unchanged by translation and carried to L(K(C))
    # by any invertible monomial map L. Distinct dimensions therefore
    # exclude even the full equivalence in the question.
    return {"p": 2, "s": 3, "t": t, "length": 1 << t,
            "parameters": [a for a, _ in pair], "rank": ranks[0],
            "kernel_dimensions": dimensions}


def main():
    count = 0
    last = None
    status, witness = "none_found", None
    note = "No equal-rank pair was separated by kernel dimension in the screened range."
    try:
        # Strict reading: compare only within identical (p,s,t), not
        # across alphabet rings or lengths. A single fixed (2,3) slice
        # can refute the universal claim. Include a1=1 as well.
        for t in range(3, 18):
            tick()
            seen = {}  # Per length, at most O(t**2) parameter triples.
            pending = None
            for a1 in range(1, (t + 1) // 3 + 1):
                tick()
                rest = t + 1 - 3 * a1
                for a2 in range(rest // 2 + 1):
                    tick()
                    a = (a1, a2, rest - 2 * a2)
                    rank, dim = screen(a)
                    first = seen.setdefault(rank, (a, dim))
                    if pending is None and first[1] != dim:
                        pending = (rank, (first, (a, dim)))
                    count += 1
                    last = (t, *a)
            if pending is not None:
                rank, pair = pending
                witness = verify(t, pair, rank)
                status = "counterexample"
                note = "The codes have equal rank but inequivalent translation stabilizers of different dimensions."
                break
    except TimeUp:
        note = "The time guard stopped the search without an independently certified counterexample."
    except Exception as exc:
        status, witness = "error", None
        note = f"The computation failed with {type(exc).__name__}: {exc}."

    checked = (f"p=2, s=3, 3<=t<=17: first {count} admissible (t,a1,a2,a3) "
               f"tuples in lexicographic order, last={last}; screened within "
               "each length for equal rank and unequal kernel dimension")
    print(json.dumps({"status": status, "checked": checked,
                      "witness": witness, "note": note}))


if __name__ == "__main__":
    main()
```
