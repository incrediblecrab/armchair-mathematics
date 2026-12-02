```python
from collections import Counter
from fractions import Fraction
from itertools import product

from sympy import Matrix, diag, eye, kronecker_product, zeros


def path(m):
    return Matrix(m, m, lambda i, j: int(abs(i - j) == 1))


def coxeter_number_of_path(adj):
    ident = eye(adj.rows)
    cartan = 2 * ident - adj
    c = ident
    for i in range(adj.rows):
        reflection = ident - ident[:, i] * cartan[i, :]
        c = c * reflection
    return next((h for h in range(1, adj.rows + 2) if c**h == ident), None)


def undecided(reason):
    print(reason)
    print("VERDICT: UNDECIDED")


def main():
    a, d = path(2), path(1)
    vertices = list(product(range(a.rows), range(d.rows)))
    white = [(i + j) % 2 == 1 for i, j in vertices]
    gamma = kronecker_product(a, eye(d.rows))
    delta = kronecker_product(eye(a.rows), d)
    # B[i,j] > 0 means i -> j. Gamma arrows start at white vertices.
    B = diag(*(1 if w else -1 for w in white)) * (gamma - delta)
    n, frozen = B.cols, B.rows - B.cols
    print(f"Vertices (b,w)={vertices}; Gamma={gamma.tolist()}; Delta={delta.tolist()}")
    print(f"Exchange matrix={B.tolist()}; mutable rank={n}; frozen variables={frozen}")

    if not (white == [False, True] and n == 2 and frozen == 0
            and gamma == path(2) and delta == zeros(2)
            and B == Matrix([[0, -1], [1, 0]])):
        return undecided("The reconstructed seed does not match the specified product.")

    h, hp = coxeter_number_of_path(a), coxeter_number_of_path(d)
    print(f"Coxeter numbers: h_Gamma={h}, h_Delta={hp}")
    if h is None or hp is None:
        return undecided("Could not establish the Coxeter numbers.")
    N = h + hp

    def mutate(s, k):
        g = sum(int(gamma[i, k]) * s[i] for i in range(n))
        dsum = sum(int(delta[i, k]) * s[i] for i in range(n))
        return s[:k] + (max(g, dsum) - s[k],) + s[k + 1:], g - dsum

    b, w = 0, 1

    def tau(s):
        s, db = mutate(s, b)
        s, dw = mutate(s, w)
        return s, (db, dw)

    # Certify periodicity on all of R^2, not just the proposed orbit.
    # These cyclic rays cover the four quadrants, splitting the positive
    # quadrant at b=w. On each cone, a comparison is linear if all earlier
    # branches were linear there. Nonopposite endpoint signs then certify
    # one maximizing linear form on the whole cone, including its boundary.
    rays = [(1, 0), (1, 1), (0, 1), (-1, 0), (0, -1)]
    fixed = 0
    for u, v in zip(rays, rays[1:] + rays[:1]):
        p, q = u, v
        for _ in range(N):
            p, diffs_p = tau(p)
            q, diffs_q = tau(q)
            if any(x * y < 0 for x, y in zip(diffs_p, diffs_q)):
                break
        else:
            if (p, q) == (u, v):
                fixed += 1
    print(f"tau^{N} certified pointwise identity on {fixed}/{len(rays)} covering cones")
    if fixed != len(rays):
        return undecided("Global tropical periodicity was not certified.")
    print(f"All-label period: {N} belt steps, time shift {2 * N}; "
          "each half-update is invertible.")

    initial = (-1, 0)  # (b(1), w(0))
    start, _ = mutate(initial, b)  # Invert the black update at fixed w(0).
    print(f"(b(1),w(0))={initial}; (b(-1),w(0))={start}")
    if mutate(start, b)[0] != initial:
        return undecided("The pre-black state did not recover the initial labeling.")

    counts = Counter()
    state = start
    for period in range(1, N + 1):
        nxt, diffs = tau(state)
        colors = tuple("red" if x > 0 else "blue" if x < 0 else "neither"
                       for x in diffs)
        counts.update(colors)
        print(f"Step {period}: {state} -> {nxt}; Gamma-Delta(b,w)={diffs}; {colors}")
        state = nxt
        if state == start:
            break
    else:
        return undecided("The orbit did not return within the certified period.")

    red = counts["red"]
    print(f"Least orbit period={period} belt steps; red={red}, blue={counts['blue']}, "
          f"neither={counts['neither']}; mean f={Fraction(red, period)}")
    print(f"Generic labeling: {counts['neither'] == 0} (not a quoted hypothesis)")
    print(f"Observed red={red}; required h_Gamma * n={h} * {n}={h * n}")
    print("VERDICT: REFUTES" if red != h * n else "VERDICT: DOES-NOT-REFUTE")


if __name__ == "__main__":
    main()
```
