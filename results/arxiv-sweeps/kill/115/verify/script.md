```python
import json
from itertools import product

import numpy as np


WITNESS = r'{"p": 2, "s": 3, "t": 17, "length": 131072, "parameters": [[2, 6, 0], [4, 1, 4]], "rank": 47, "kernel_dimensions": [9, 10]}'


def measure(a, s):
    q = 1 << s
    steps = [1 << i for i, count in enumerate(a) for _ in range(count)]
    tails = product(*(range(0, q, d) for d in steps[1:]))
    columns = np.array([(1,) + tail for tail in tails], dtype=np.int64)

    def gray_word(values):
        u = values % q
        blocks = [u >> (s - 1)]
        for j in range(s - 1):
            digit = (u >> j) & 1
            blocks += [block ^ digit for block in blocks]
        bits = np.column_stack(blocks)
        return int.from_bytes(np.packbits(bits, bitorder="little").tobytes(), "little")

    basis = {}

    def encode(word):
        # Extend an echelon basis while assigning permanent binary coordinates.
        label = 0
        while word:
            pivot = word.bit_length() - 1
            if pivot not in basis:
                tag = 1 << len(basis)
                basis[pivot] = (word, tag)
                return label ^ tag
            row, tag = basis[pivot]
            word ^= row
            label ^= tag
        return label

    # A row divisible by d needs coefficients only modulo q/d. Adding
    # q/(2d) to its coefficient toggles only the top digit at each entry,
    # hence XORs a fixed Gray word regardless of the other coefficients.
    # These translations span L, and the code is a union of full L-cosets.
    half_orders = [q // (2 * d) for d in steps]
    for j, half in enumerate(half_orders):
        encode(gray_word(half * columns[:, j]))
    dim_l = len(basis)

    # The first dim_l label bits represent L. Enumerating all remaining
    # coefficient choices and dropping those bits gives exactly H/L.
    quotient = set()
    for coeffs in product(*(range(half) for half in half_orders)):
        values = columns @ np.array(coeffs, dtype=np.int64)
        quotient.add(encode(gray_word(values)) >> dim_l)

    # Zero belongs to the quotient set, so every period belongs to it.
    # Translation is bijective, making containment sufficient for equality.
    periods = sum(all((x ^ d) in quotient for x in quotient) for d in quotient)
    if periods == 0 or periods & (periods - 1):
        raise ArithmeticError("The translation stabilizer must have power-of-two size")

    # The stabilizer of H is the full inverse image of the quotient stabilizer.
    length = len(columns) * (q // 2)
    return length, len(basis), dim_l + periods.bit_length() - 1


def check(w):
    p, s, t = w["p"], w["s"], w["t"]
    params = w["parameters"]
    if p != 2 or s < 2 or t < 0 or len(params) != 2:
        return False, "The witness does not specify a valid pair for this binary checker."
    for a in params:
        if (len(a) != s or any(type(x) is not int or x < 0 for x in a)
                or a[0] < 1 or sum((s - i) * x for i, x in enumerate(a)) != t + 1):
            return False, "A parameter vector violates the defining constraints."

    (n0, r0, k0), (n1, r1, k1) = [measure(a, s) for a in params]
    if n0 != p**t or n1 != p**t:
        return False, "The reconstructed codes do not both have the required length."

    if r0 != r1:
        reason = f"The reconstructed ranks are {r0} and {r1}, so the equal-rank hypothesis fails"
    elif k0 == k1:
        reason = f"Both codes have rank {r0} and kernel dimension {k0}, so the claimed invariant does not distinguish them"
    else:
        # K(MH + v) = M K(H) for every invertible monomial map M.
        reason = (f"Both length-{n0} codes have rank {r0}, but their kernel dimensions "
                  f"are {k0} and {k1}, whereas equivalence preserves kernel dimension")

    if (w["length"] != n0 or not (r0 == w["rank"] == r1)
            or w["kernel_dimensions"] != [k0, k1]):
        reason += "; the reported data do not all match the reconstruction"
    return r0 == r1 and k0 != k1, reason + "."


if __name__ == "__main__":
    refutes, reason = check(json.loads(WITNESS))
    print(json.dumps({"refutes": refutes, "reason": reason}))
```
