```python
import json

WITNESS = """
{"d": 7, "a": 1, "b": 2, "D": [0, 1, 2],
 "encoding": "Bit j is coordinate j over F2; column j encodes A(e_j).",
 "H_generators_columns": [[1, 3, 4, 8, 16, 32, 64],
                          [1, 2, 5, 8, 16, 32, 64],
                          [1, 2, 4, 9, 16, 32, 64],
                          [1, 2, 4, 8, 17, 32, 64],
                          [1, 2, 4, 8, 16, 33, 64],
                          [1, 2, 4, 8, 16, 32, 65]]}
"""


def check(witness):
    d, a, b = witness["d"], witness["a"], witness["b"]
    if d < 3:
        return False, "The dimension is less than three."

    V = range(1 << d)
    W = {0, a, b, a ^ b}
    D = set(witness["D"])
    if a not in V or b not in V or len(W) != 4:
        return False, "The supplied vectors are not independent vectors of V."
    if D != {0, a, b}:
        return False, "The supplied D is not the required set."

    generators = []
    for columns in witness["H_generators_columns"]:
        if len(columns) != d or any(col not in V for col in columns):
            return False, "A generator has invalid columns."
        images = [0]
        for col in columns:
            # The new half has the next input bit set.
            images += [y ^ col for y in images]
        if len(set(images)) != len(V):
            return False, "A supplied generator is not invertible."
        generators.append(tuple(images))

    identity = tuple(V)
    seen = {identity}
    pending = [identity]
    while pending:
        h = pending.pop()
        for gen in generators:
            product = tuple(gen[y] for y in h)
            if product not in seen:
                seen.add(product)
                pending.append(product)
    H = tuple(seen)  # Closure under finite permutations includes their inverses.

    def stabilizer(Y):
        return {
            (i, c)
            for i, h in enumerate(H)
            for c in V
            if {h[y] ^ c for y in Y} == Y
        }

    K = stabilizer(D)
    N = {(i, c) for i, c in K if all((H[i][x] ^ c) == x for x in W)}
    if not 1 < len(N) < len(K):
        return False, f"The strict kernel-size hypothesis fails with |N|={len(N)} and |K|={len(K)}."

    # K preserves W, the affine span of D, so N is the kernel of its action
    # on W; the quotient is cyclic whenever its order is two or three.
    q = len(K) // len(N)
    if q not in (2, 3):
        return False, f"The quotient has order {q}, not two or three."

    largest = 0
    for w in V:
        if w in W:
            continue
        orbit = {H[i][w] ^ c for i, c in K}
        largest = max(largest, len(orbit))
        if len(orbit) >= 4:
            return False, f"Outside point {w} has {len(orbit)} distinct images under K."
        if orbit == {w} and stabilizer(D | {w}) == K:
            return False, f"Outside point {w} is fixed by K and its four-point set has stabilizer K."

    return True, (
        f"The hypotheses hold with |N|={len(N)}, |K|={len(K)}, and |K/N|={q}, "
        f"but no outside fixed point has the required stabilizer and the largest outside orbit has size {largest}."
    )


if __name__ == "__main__":
    refutes, reason = check(json.loads(WITNESS))
    print(json.dumps({"refutes": refutes, "reason": reason}))
```
