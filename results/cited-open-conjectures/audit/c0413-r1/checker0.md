```python
from itertools import permutations


def compose(p, q):
    return tuple(p[i] for i in q)  # Apply q first, then p.


def inverse(p):
    return tuple(p.index(i) for i in range(len(p)))


def main():
    u = [
        0, 0, 0, 2, 6, 7, -5, 0, 0, -6,
        -2, -2, 0, 0, 0, 3, 0, 0, 0, -1,
        0, 0, -2, 0, -1, 0, 0, 0, -5, 0,
        0, 0, 0, -2, 1, -1, 0, 3, 0, 6,
        7, 2, 0, 4, 0, 0, 0, 0, 0, -2,
        0, -2, -6, -2, 0, 0, 0, -1, 1, -2,
    ]

    Q = []
    for p in permutations(range(5)):  # Lexicographic on the sorted input.
        inversions = sum(p[i] > p[j] for j in range(5) for i in range(j))
        if inversions % 2 == 0:
            Q.append(p)

    n = len(Q)
    index = {p: i for i, p in enumerate(Q)}
    right_factors = [(y, inverse(y)) for y in Q]
    op = [
        [index.get(compose(compose(y, x), yi)) for y, yi in right_factors]
        for x in Q
    ]

    outside = sum(v is None for row in op for v in row)
    integral_vector = len(u) == n and all(type(a) is int for a in u)
    print(f"|Q| = {n}; products outside Q = {outside}/{n*n}")
    print(f"Coefficient count = {len(u)}; integer vector indexed by Q = {integral_vector}")
    if outside:
        print("VERDICT: DOES-NOT-REFUTE")
        return

    I = range(n)
    bijections = sum(len({op[x][z] for x in I}) == n for z in I)
    # Test R_z(x ◁ y) = R_z(x) ◁ R_z(y) for every ordered triple.
    hom_failures = sum(
        op[op[x][y]][z] != op[op[x][z]][op[y][z]]
        for z in I for x in I for y in I
    )
    fixed = sum(op[x][x] == x for x in I)
    quandle = bijections == n and hom_failures == 0 and fixed == n
    print(f"Bijective right multiplications = {bijections}/{n}")
    print(f"Right-multiplication homomorphism failures = {hom_failures}/{n**3}")
    print(f"Diagonal products equal to their input = {fixed}/{n}")
    print(f"Q is a quandle = {quandle}; u belongs to Z[Q] = {quandle and integral_vector}")

    if not integral_vector:
        print("VERDICT: DOES-NOT-REFUTE")
        return

    square = [0] * n
    for x, a in enumerate(u):
        for y, b in enumerate(u):
            square[op[x][y]] += a * b

    nonzero = any(u)
    idempotent = square == u
    augmentation = sum(u)
    print(f"u * u = {square}")
    print(f"u is nonzero = {nonzero}; u * u equals u = {idempotent}")
    print(f"Augmentation of u = {augmentation}")
    refutes = quandle and nonzero and idempotent and augmentation != 1
    print("VERDICT: REFUTES" if refutes else "VERDICT: DOES-NOT-REFUTE")


if __name__ == "__main__":
    main()
```
