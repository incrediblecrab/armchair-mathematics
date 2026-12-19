```python
from itertools import combinations, permutations, product
from math import comb

import sympy as sp


def audit():
    N, K = 4, 3
    V = tuple(range(1, N + 1))
    levels = tuple(range(K))
    arcs = ((1, 2), (1, 3), (1, 4), (2, 3), (3, 4), (4, 2))
    wins_tie = set(arcs)
    f = (-1, -16, -32, -48)

    pairs = [tuple(sorted(arc)) for arc in arcs]
    complete = set(pairs) == set(combinations(V, 2))
    oriented = (len(pairs) == len(set(pairs))
                and all(i in V and j in V and i != j for i, j in arcs))
    cycle = next(((a, b, c, a) for a, b, c in permutations(V, 3)
                  if {(a, b), (b, c), (c, a)} <= wins_tie), None)
    increments = tuple(x - y for x, y in zip(f, f[1:]))
    nonconstant = len(set(f)) > 1
    affine = len(set(increments)) <= 1

    print("Target: universal directed-cycle extension, not the total-order theorem")
    print(f"N={N}, K={K}, vertices={V}, levels={levels}")
    print(f"Tie winner -> loser: {arcs}; directed cycle: {cycle}")
    print(f"f={f}, increments={increments}, affine={affine}, "
          f"strictly decreasing={all(d > 0 for d in increments)}")
    hypotheses = {
        "N >= 3": N >= 3,
        "K >= 3": K >= 3,
        "complete conflict graph": complete,
        "one deterministic direction per conflict edge": oriented,
        "directed cycle": cycle is not None,
        "payoff defined on exactly ranks 0 through N-1": len(f) == N,
        "nonconstant payoff": nonconstant,
    }
    print("Hypotheses:", hypotheses)
    if not all(hypotheses.values()):
        return "DOES-NOT-REFUTE"

    profiles = list(product(levels, repeat=N))
    index = {s: a for a, s in enumerate(profiles)}
    payoffs = []
    edges = []
    for a, s in enumerate(profiles):
        positions = [
            sum(y > x or (y == x and (j, i) in wins_tie)
                for j, y in enumerate(s, 1) if j != i)
            for i, x in enumerate(s, 1)
        ]
        payoffs.append(tuple(f[p] for p in positions))
        for coord, x in enumerate(s):
            for y in range(x + 1, K):
                t = s[:coord] + (y,) + s[coord + 1:]
                edges.append((a, index[t], coord))

    expected = N * K**(N - 1) * comb(K, 2)
    print(f"Profiles={len(index)}, unilateral raises={len(edges)}")
    if not (len(index) == K**N and len(set(edges)) == len(edges) == expected):
        return "UNDECIDED (game graph enumeration failed)"

    D = sp.zeros(len(edges), len(profiles))
    for e, (a, b, _) in enumerate(edges):
        D[e, a], D[e, b] = -1, 1
    u = sp.Matrix([payoffs[b][i] - payoffs[a][i] for a, b, i in edges])

    # The graph is connected: every profile is reachable from all-zero by raises.
    # Fixing the all-zero potential to zero removes only the constant ambiguity.
    B = D[:, 1:]
    phi = (B.T * B).LUsolve(B.T * u)
    gradient = B * phi
    h = u - gradient
    total, pot, harm = u.dot(u), gradient.dot(gradient), h.dot(h)
    div_free = D.T * h == sp.zeros(len(profiles), 1)
    print(f"E_tot={total}, E_pot={pot}, E_harm={harm}, divergence-free={div_free}")
    if not div_free or total != pot + harm:
        return "UNDECIDED (exact projection check failed)"
    if total == 0:
        return "UNDECIDED (potential share is undefined)"

    rho = pot / total
    bound = sp.Rational(N - 1, N)
    print(f"rho_pot={rho}, bound={bound}, rho_pot-bound={rho - bound}")
    satisfies = rho <= bound and ((rho == bound) == affine)
    return "DOES-NOT-REFUTE" if satisfies else "REFUTES"


if __name__ == "__main__":
    print("VERDICT:", audit())
```
