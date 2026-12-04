#!/usr/bin/env python3
"""Gate for results/priority-coordination-cyclic-ties.

Setting (arXiv:2610.05832v1, Sections II-A to II-C): N agents choose levels s_i in {0, ..., K-1}. Ties are broken by an
orientation of the complete conflict graph K_N, j -> i meaning that j is served before i on a tie. The conflict
position is pos(i, s) = #{j != i : s_j > s_i or (s_j = s_i and j -> i)} (Eq. (5)), and u_i(s) = f(pos(i, s)). The game
graph has one edge (i, s -> s') for every agent i, profile s and level s'_i > s_i; the flow is u_i(s') - u_i(s), the
gradient of phi is phi(s') - phi(s), and flows carry the counting inner product. E_pot is the squared norm of the
projection of u onto the gradients, E_harm the squared norm of the rest, and rho_pot = E_pot / (E_pot + E_harm).

The projection is computed by solving the normal equations exactly (Fractions, phi(0) = 0) and checking that the
residual has zero divergence at every profile.

Checks:
- the paper's own numbers: Theorem 2's example (K = 2, N = 7, index protocol, increments (9, 8, 6, 4, 2, 1)) has
  rho_pot = 53454277/62354880, and by Proposition 2 the linear payoff on K_4 with K = 3 has E_pot = 648 and
  E_harm = 216 under every orientation;
- the witness: N = 4, K = 3, orientation 0->1, 0->2, 0->3, 1->2, 2->3, 3->1, f = (-1, -16, -32, -48): ||u||^2 = 213244,
  E_pot = 8640811/54, E_harm = 2874365/54, rho_pot = 8640811/11515176 > 3/4; the certificate phi = 16 sum_i s_i
  leaves ||u - d phi||^2 = 53308 < 213244/4;
- the controls: the same f under the index protocol has rho_pot = 647297/863136 < 3/4;
- the equality case: N = K = 3, the triangle 0->1->2->0, f = (0, -1, -3) and (0, -5, -6) both have rho_pot = 2/3, and
  f = (0, -1, -3) under the total order 0->1, 1->2, 0->2 has rho_pot = 124/189.
Standard library only. Exit 0 only if every check passes.
"""

import sys
from fractions import Fraction as Fr
from itertools import product


def energies(N, K, beats, f, phi=None):
    S = list(product(range(K), repeat=N))
    idx = {s: k for k, s in enumerate(S)}

    def pos(i, s):
        return sum(1 for j in range(N) if j != i and (s[j] > s[i] or (s[j] == s[i] and (j, i) in beats)))

    E = []
    for i in range(N):
        for s in S:
            for t in range(s[i] + 1, K):
                d = list(s)
                d[i] = t
                d = tuple(d)
                E.append((idx[s], idx[d], Fr(f[pos(i, d)] - f[pos(i, s)])))
    n = len(S)
    L = [[Fr(0)] * n for _ in range(n)]
    b = [Fr(0)] * n
    for a, c, u in E:
        L[a][a] += 1
        L[c][c] += 1
        L[a][c] -= 1
        L[c][a] -= 1
        b[c] += u
        b[a] -= u
    m = n - 1
    A = [L[r][1:] + [b[r]] for r in range(1, n)]
    for col in range(m):
        p = next(r for r in range(col, m) if A[r][col] != 0)
        A[col], A[p] = A[p], A[col]
        pv = A[col][col]
        A[col] = [x / pv for x in A[col]]
        for r in range(m):
            if r != col and A[r][col] != 0:
                fac = A[r][col]
                A[r] = [x - fac * y for x, y in zip(A[r], A[col])]
    psi = [Fr(0)] + [A[r][m] for r in range(m)]
    div = [Fr(0)] * n
    for a, c, u in E:
        r = u - (psi[c] - psi[a])
        div[c] += r
        div[a] -= r
    assert all(x == 0 for x in div), "normal equations not solved"
    utot = sum(u * u for _, _, u in E)
    epot = sum((psi[c] - psi[a]) ** 2 for a, c, _ in E)
    eharm = sum((u - (psi[c] - psi[a])) ** 2 for a, c, u in E)
    assert epot + eharm == utot
    resid = None
    if phi is not None:
        resid = sum((u - (Fr(phi(S[c])) - Fr(phi(S[a])))) ** 2 for a, c, u in E)
    return {"edges": len(E), "u2": utot, "epot": epot, "eharm": eharm, "rho": epot / utot, "resid": resid}


FAILS = 0


def check(name, ok):
    global FAILS
    print(("PASS " if ok else "FAIL ") + name)
    if not ok:
        FAILS += 1


INDEX7 = {(j, i) for i in range(7) for j in range(7) if j < i}
CYC4 = {(0, 1), (0, 2), (0, 3), (1, 2), (2, 3), (3, 1)}
TOT4 = {(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)}
TRI3 = {(0, 1), (1, 2), (2, 0)}
TOT3 = {(0, 1), (1, 2), (0, 2)}

r = energies(7, 2, INDEX7, [0, -9, -17, -23, -27, -29, -30])
check("Theorem 2's example (K = 2, N = 7): rho_pot = 53454277/62354880 as printed on page 9", r["rho"] == Fr(53454277, 62354880))

for name, o in (("witness orientation", CYC4), ("index protocol", TOT4)):
    r = energies(4, 3, o, [0, -1, -2, -3])
    check(f"Proposition 2, linear payoff, {name}: E_pot = 648, E_harm = 216", (r["epot"], r["eharm"]) == (648, 216))

r = energies(4, 3, CYC4, [-1, -16, -32, -48], phi=lambda s: 16 * sum(s))
check("witness: 324 edges", r["edges"] == 324)
check("witness: ||u||^2 = 213244", r["u2"] == 213244)
check("witness: E_pot = 8640811/54, E_harm = 2874365/54", (r["epot"], r["eharm"]) == (Fr(8640811, 54), Fr(2874365, 54)))
check("witness: rho_pot = 8640811/11515176 > 3/4", r["rho"] == Fr(8640811, 11515176) and r["rho"] > Fr(3, 4))
check("witness: ||u - d phi||^2 = 53308 and 4 * 53308 < 213244", r["resid"] == 53308 and 4 * r["resid"] < r["u2"])

r = energies(4, 3, TOT4, [-1, -16, -32, -48])
check("control, index protocol: rho_pot = 647297/863136 < 3/4", r["rho"] == Fr(647297, 863136) and r["rho"] < Fr(3, 4))

for f in ([0, -1, -3], [0, -5, -6]):
    r = energies(3, 3, TRI3, f)
    check(f"triangle, f = {tuple(f)}: rho_pot = 2/3", r["rho"] == Fr(2, 3))
r = energies(3, 3, TRI3, [0, -1, -3])
check("triangle, f = (0, -1, -3): E_pot = 168, E_harm = 84", (r["epot"], r["eharm"]) == (168, 84))
r = energies(3, 3, TOT3, [0, -1, -3])
check("control, total order on K_3, f = (0, -1, -3): rho_pot = 124/189", r["rho"] == Fr(124, 189))

print(f"{FAILS} failed")
sys.exit(1 if FAILS else 0)
