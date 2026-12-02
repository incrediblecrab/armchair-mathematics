#!/usr/bin/env python3
"""Gate for results/saegusa-trace-minimal.

Statement (Conjecture 23 of P. Romero and L. Petingi, arXiv:2610.36127v1, page 6, attributed to T. Saegusa): in each
nonempty class R_{n+k}(2n) of (n+k)-regular graphs on 2n vertices, k in {2, ..., n-1}, the join E_{n-k} ^ S(n+k, 2k) is
trace-minimal, where S(N, d) is any trace-minimal graph in R_d(N). Trace-minimal (Definition 14, page 5): the sequence
a_i = tr A^i is lexicographically smallest in the class. Since a_1 = 0 and a_2 = 2|E| are constant on the class, a
trace-minimal graph has the fewest triangles (a_3 = 6 tau).

Witness: n = 72, k = 23, class R_95(144). H = K_{48,48,48} minus a perfect matching has tau(H) = 107136. Every
J = E_49 ^ S with S in R_46(95) has tau(J) = tau(S) + 49 * 2185, and tau(S) >= 78 by a written argument whose
arithmetic is checked here, so a_3(J) >= 642858 > 642816 = a_3(H): no such J is trace-minimal.

Checks: H's degrees and traces by explicit integer matrix powers and by enumeration of vertex triples, on two different
perfect matchings; one explicit J (S = circulant on 95 vertices with jumps 1..23); each arithmetic step of the bound;
the family p = 30..60 (H_p = K_{p,p,p} minus a perfect matching, n = 3p/2, k = p/2 - 1). Standard library only.
Exit 0 only if every check passes.
"""
import itertools
import math
import sys
import time

T0 = time.time()
OK = []


def check(name, cond):
    OK.append(bool(cond))
    print(("PASS  " if cond else "FAIL  ") + name + "   [%.1fs]" % (time.time() - T0), flush=True)


# ---------------------------------------------------------------- graphs
def tripartite_minus_matching(p, which=1, drop=None):
    """adjacency sets of K_{p,p,p} minus a perfect matching; vertex (part c, index i) is c*p + i."""
    assert p % 2 == 0
    h = p // 2
    v = lambda c, i: c * p + i
    if which == 1:
        M = [(v(0, i), v(1, i)) for i in range(h)] + [(v(1, i + h), v(2, i)) for i in range(h)] + \
            [(v(2, i + h), v(0, i + h)) for i in range(h)]
    elif which == 2:
        M = [(v(0, i), v(1, p - 1 - i)) for i in range(h)] + [(v(1, i), v(2, p - 1 - i)) for i in range(h)] + \
            [(v(2, i), v(0, p - 1 - i)) for i in range(h)]
    else:  # planted: not a matching (two removed edges share vertex 0)
        M = [(v(0, 0), v(1, 0)), (v(0, 0), v(2, 0))]
    if drop is not None:
        M = M[:drop]
    adj = [set() for _ in range(3 * p)]
    for a in range(3 * p):
        for b in range(3 * p):
            if a // p != b // p:
                adj[a].add(b)
    for a, b in M:
        adj[a].discard(b); adj[b].discard(a)
    return adj, M


def circulant(N, jumps):
    adj = [set() for _ in range(N)]
    for i in range(N):
        for s in jumps:
            adj[i].add((i + s) % N); adj[i].add((i - s) % N)
    return adj


def join_with_independent(S, e):
    """E_e ^ S: e new vertices, independent, each joined to every vertex of S."""
    N = len(S); adj = [set(x) for x in S] + [set() for _ in range(e)]
    for u in range(N, N + e):
        for w in range(N):
            adj[u].add(w); adj[w].add(u)
    return adj


def is_simple(adj):
    return all(i not in adj[i] and all(i in adj[j] for j in adj[i]) for i in range(len(adj)))


def traces_matrix(adj):
    """a_1, a_2, a_3 = tr A, tr A^2, tr A^3 by explicit integer matrix multiplication."""
    N = len(adj)
    A = [[1 if j in adj[i] else 0 for j in range(N)] for i in range(N)]
    A2 = [[sum(A[i][l] * A[l][j] for l in range(N)) for j in range(N)] for i in range(N)]
    a1 = sum(A[i][i] for i in range(N))
    a2 = sum(A2[i][i] for i in range(N))
    a3 = sum(A2[i][l] * A[l][i] for i in range(N) for l in range(N))
    return a1, a2, a3


def triangles_enum(adj):
    """number of triangles by enumerating vertex triples i < j < l."""
    N = len(adj); t = 0
    for i in range(N):
        for j in range(i + 1, N):
            if j not in adj[i]:
                continue
            for l in range(j + 1, N):
                if l in adj[i] and l in adj[j]:
                    t += 1
    return t


def degrees(adj):
    return {len(x) for x in adj}


# ================================================================ H in R_95(144)
p = 48; n, k = 72, 23
check("class: n = 72, k = 23 lies in {2, ..., 71}; R_95(144) is the class; n - k = 49 and S(n+k, 2k) = S(95, 46)",
      2 <= k <= n - 1 and n + k == 95 and 2 * n == 144 and n - k == 49 and 2 * k == 46)
H1, M1 = tripartite_minus_matching(p, 1)
H2, M2 = tripartite_minus_matching(p, 2)
for name, Hx, Mx in (("matching 1", H1, M1), ("matching 2", H2, M2)):
    cover = sorted(x for e in Mx for x in e)
    check("H (%s): 72 removed edges cover all 144 vertices once, all between different parts; H is simple and "
          "95-regular" % name,
          len(Mx) == 72 and cover == list(range(144)) and all(a // p != b // p for a, b in Mx)
          and is_simple(Hx) and degrees(Hx) == {95})
tr1 = traces_matrix(H1); tri1 = triangles_enum(H1)
tr2 = traces_matrix(H2); tri2 = triangles_enum(H2)
print("      H traces (a1, a2, a3): matching 1 %s, matching 2 %s; triangles by enumeration %d, %d" % (tr1, tr2, tri1, tri2),
      flush=True)
check("H: exact traces a_1, a_2, a_3 = 0, 13680, 642816 by matrix powers, for both matchings",
      tr1 == tr2 == (0, 13680, 642816))
check("H: 107136 triangles by triple enumeration, for both matchings, = a_3/6 = 48^3 - 72*48",
      tri1 == tri2 == 107136 == 642816 // 6 == 48 ** 3 - 72 * 48)

# ================================================================ one explicit J = E_49 ^ S, S in R_46(95)
S = circulant(95, range(1, 24))
J = join_with_independent(S, 49)
check("S = circulant(95; 1..23) is simple and 46-regular with 2185 edges; J = E_49 ^ S is simple and 95-regular on 144 "
      "vertices", is_simple(S) and degrees(S) == {46} and sum(len(x) for x in S) // 2 == 2185
      and len(J) == 144 and is_simple(J) and degrees(J) == {95})
tS = triangles_enum(S); trJ = traces_matrix(J); tJ = triangles_enum(J)
print("      tau(S) = %d   J traces %s   tau(J) = %d" % (tS, trJ, tJ), flush=True)
check("J: a_1 = 0 and a_2 = 13680 equal H's, and tau(J) = tau(S) + 49*2185 = tau(S) + 107065 (two methods)",
      trJ[0] == 0 and trJ[1] == 13680 and tJ == tS + 49 * 2185 == tS + 107065 and trJ[2] == 6 * tJ)
check("J: a_3(J) > a_3(H), so H precedes this J lexicographically", trJ[2] > tr1[2])

# ================================================================ the universal bound tau(S) >= 78 (arithmetic steps)
d, N = 46, 95
eS = N * d // 2
check("cut slack: every bipartition of S crosses at most 46*47 edges, leaving at least 2185 - 2162 = 23 uncrossed; "
      "after deleting any 3 edges at least 20 remain, so S and S minus a triangle's edges are not bipartite",
      eS == 2185 and max(min(a, N - a) * d for a in range(N + 1)) == 2162 and eS - 2162 == 23 and 23 - 3 > 0)
check("Andrasfai-Erdos-Sos: minimum degree 46 (and 44 after deleting one triangle's edges) exceeds 2*95/5 = 38",
      5 * 46 > 2 * N and 5 * 44 > 2 * N)
check("shortest odd cycle of length L >= 5 with minimum degree 44 is impossible: 44L > 2L + 2(95 - L) for every odd "
      "L in 5..95", all(44 * L > 2 * L + 2 * (N - L) for L in range(5, N + 1, 2)))
check("C(r,2) >= r - 1 for r = 0..3, so a triangle X has at least 1 + 3*44 - 92 = 41 triangles sharing an edge with it",
      all(math.comb(r, 2) >= r - 1 for r in range(4)) and 1 + 3 * 44 - (N - 3) == 41)


def max_shared(nv):
    """over pairs of edge-disjoint triangles of K_nv, the most triangles containing an edge of each (none of the two)."""
    V = range(nv); T = [frozenset(t) for t in itertools.combinations(V, 3)]
    E = lambda t: {frozenset(e) for e in itertools.combinations(sorted(t), 2)}
    best = 0
    for X1, X2 in itertools.combinations(T, 2):
        if E(X1) & E(X2):
            continue
        c = sum(1 for t in T if t not in (X1, X2) and E(t) & E(X1) and E(t) & E(X2))
        best = max(best, c)
    return best


check("two edge-disjoint triangles share at most 4 further triangles containing an edge of each (brute force in K_7, "
      "where every candidate triangle is present)", max_shared(7) == 4)
check("so tau(S) >= 2*41 - 4 = 78 and a_3(J) >= 6*(107065 + 78) = 642858 > 642816 = a_3(H)",
      2 * 41 - 4 == 78 and 6 * (107065 + 78) == 642858 > 642816)
check("context: Lemma 18 of 2610.36127v1 (n >= d^3) does not apply, 144 < 48^3, and Lemma 17's alternative "
      "n <= mu(48, 46) holds since mu(48,46) >= (46/4)(49^2 - 46^2) = 3277.5 >= 144",
      144 < 48 ** 3 and (46 * (49 ** 2 - 46 ** 2)) / 4 == 3277.5 and 3277.5 >= 144)


# ================================================================ the family p even, n = 3p/2, k = p/2 - 1
def family_conditions(q):
    tauH = q ** 3 - 3 * q * q // 2
    deg_S, nv_S = q - 2, 2 * q - 1
    e_S = nv_S * deg_S // 2
    need = tauH - (q + 1) * e_S + 1            # H precedes E_{q+1} ^ S iff tau(S) >= need
    bound = 2 * (1 + 3 * (q - 4) - (nv_S - 3)) - 4
    aes = 5 * (q - 4) > 2 * nv_S
    slack = e_S - max(min(a, nv_S - a) * deg_S for a in range(nv_S + 1))
    return tauH, need, bound, aes, slack


rows = {q: family_conditions(q) for q in range(30, 61, 2)}
check("family: H beats every E_{p+1} ^ S exactly when tau(S) > 3p/2 - 1, and the argument gives tau(S) >= 2p - 18, "
      "for every even p in 30..60", all(r[1] == 3 * q // 2 and r[2] == 2 * q - 18 for q, r in rows.items()))
wins = [q for q, r in rows.items() if r[2] >= r[1] and r[3] and r[4] > 3]
check("family: all three conditions (bound, Andrasfai, cut slack > 3) hold exactly for p = 36, 38, ..., 60",
      wins == list(range(36, 61, 2)))
fam_ok = True
for q in (30, 36, 40):
    Hq, _ = tripartite_minus_matching(q, 1)
    trq = traces_matrix(Hq)
    fam_ok &= degrees(Hq) == {2 * q - 1} and trq[2] == 6 * rows[q][0] and triangles_enum(Hq) == rows[q][0]
check("family: explicit H_p for p = 30, 36, 40 is (2p-1)-regular with tau = p^3 - 3p^2/2 (matrix powers and "
      "enumeration)", fam_ok)
check("family: n = 3p/2 and k = p/2 - 1 satisfy 2 <= k <= n - 1, and R_{p-2}(2p-1) is nonempty, for p = 36..60",
      all(2 <= q // 2 - 1 <= 3 * q // 2 - 1 and ((2 * q - 1) * (q - 2)) % 2 == 0 for q in range(36, 61, 2)))

# ================================================================ planted defects
K = [set(b for b in range(144) if b // 48 != a // 48) for a in range(144)]
check("planted: K_{48,48,48} without removing a matching is 96-regular, so it is not in the class", degrees(K) == {96})
Hbad, _ = tripartite_minus_matching(p, 3)
check("planted: removing two edges at one vertex instead of a perfect matching breaks regularity",
      degrees(Hbad) != {95})
Hdrop, _ = tripartite_minus_matching(p, 1, drop=71)
check("planted: removing only 71 matching edges breaks regularity", degrees(Hdrop) != {95})
Jbad = join_with_independent(S, 48)
check("planted: E_48 ^ S has 143 vertices and is not 95-regular", len(Jbad) == 143 and degrees(Jbad) != {95})
r34 = family_conditions(34)
check("planted: at p = 34 the bound 2p - 18 = 50 falls short of the needed 3p/2 = 51, so the argument stops there",
      r34[2] == 50 and r34[1] == 51 and not r34[2] >= r34[1])

print()
print("%d of %d checks passed" % (sum(OK), len(OK)))
if all(OK):
    print("ALL CHECKS PASSED")
sys.exit(0 if all(OK) else 1)
