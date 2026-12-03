"""Two checks behind remarks in the README's prior-work section (Python standard library and sympy).

A. Churchill, Churchill, Fernando and Kousik (arXiv:2608.09149v2, Theorem 3.8 and Example 3.9) set up the
   augmentation-0 idempotents of k[Core(D3)] but solve only over F2. Here u*u = u and eps(u) = 0 are solved
   exactly over Q in Q[Core(D3)], built from the definition x * y = y x^-1 y: every nonzero solution has a
   coefficient with denominator 3, so Z[Core(D3)] has no nonzero idempotent of augmentation 0.
B. Bardakov and Elhamdadi (arXiv:2601.07057, Proposition 6.2) show that every idempotent of Z[X] has augmentation 1
   for a 6-element quandle X given by its right translations. X is isomorphic to the conjugacy class of
   transpositions of S4 under conjugation, it is not medial, and its right translations are distinct (Ret(X) = X).

Exit status 0 when every check passes.
"""
import itertools
import sys

import sympy as sp

fails = []


def check(name, ok):
    print(("PASS " if ok else "FAIL ") + name)
    if not ok:
        fails.append(name)


def is_quandle(n, op):
    return (all(op[i][i] == i for i in range(n))
            and all(len({op[i][j] for i in range(n)}) == n for j in range(n))
            and all(op[op[a][b]][c] == op[op[a][c]][op[b][c]] for a in range(n) for b in range(n) for c in range(n)))


def is_medial(n, op):
    return all(op[op[a][b]][op[c][d]] == op[op[a][c]][op[b][d]] for a, b, c, d in itertools.product(range(n), repeat=4))


# ---- A. Core(D3) over Q
m = 3
G = sorted(itertools.permutations(range(m)))  # D3 = S3 as permutations of {0,1,2}
mul = lambda p, q: tuple(p[q[i]] for i in range(m))
inv = lambda p: tuple(sorted(range(m), key=lambda i: p[i]))
n = len(G)
op = [[G.index(mul(mul(G[j], inv(G[i])), G[j])) for j in range(n)] for i in range(n)]  # x * y = y x^-1 y
check("Core(D3) satisfies the quandle axioms", is_quandle(n, op))
check("Core(D3) is not medial", not is_medial(n, op))

x = sp.symbols(f"x0:{n}")


def idem_system(xs):
    sq = [0] * n
    for i in range(n):
        for j in range(n):
            sq[op[i][j]] += xs[i] * xs[j]
    return [sp.expand(sq[k] - xs[k]) for k in range(n)]


eqs = idem_system(x) + [sum(x)]
sols = sp.solve(eqs, x, dict=True)
vals = [tuple(s.get(v, v) for v in x) for s in sols]
check("every solution is fully determined (no free parameters)", all(all(c.is_Rational for c in t) for t in vals))
nonzero = [t for t in vals if any(c != 0 for c in t)]
print(f"   {len(vals)} solutions over Q, {len(nonzero)} nonzero")
for t in nonzero:
    print("   ", t)
check("each solution satisfies u*u = u and eps(u) = 0", all(all(e.subs(dict(zip(x, t))) == 0 for e in eqs) for t in vals))
check("the zero solution is among them", tuple([0] * n) in vals)
check("nonzero solutions exist over Q (the solver finds solutions)", len(nonzero) > 0)
check("no nonzero solution is integral", all(any(c.q != 1 for c in t) for t in nonzero))
check("every nonzero solution has a denominator-3 coefficient", all(any(c.q == 3 for c in t) for t in nonzero))
gb = sp.groebner(eqs, *x, order="lex")
check("the Groebner basis over Q does not contain 1 (the system is consistent)", list(gb.exprs) != [1])

# control: dropping eps(u) = 0 gives back the basis elements e_x as integral idempotents
basis_ok = all(all(e.subs({x[k]: (1 if k == i else 0) for k in range(n)}) == 0 for e in idem_system(x)) for i in range(n))
check("control: each basis element e_x is an integral idempotent (augmentation 1)", basis_ok)
# control: an altered table (x * y = x, the trivial quandle on 6 points) has integral augmentation-0 elements? It must not:
# in a trivial quandle u*u = eps(u) u, so eps(u) = 0 forces u = 0. The solver must report only u = 0.
triv = [[i for j in range(n)] for i in range(n)]
sq = [0] * n
for i in range(n):
    for j in range(n):
        sq[triv[i][j]] += x[i] * x[j]
tsols = sp.solve([sp.expand(sq[k] - x[k]) for k in range(n)] + [sum(x)], x, dict=True)
check("control: the trivial quandle of order 6 has only u = 0 with eps(u) = 0", [tuple(s.get(v, v) for v in x) for s in tsols] == [tuple([0] * n)])

# ---- B. Bardakov-Elhamdadi's 6-element quandle X (right translations R_y, x * y = R_y(x))
cyc = {1: [(3, 5), (4, 6)], 2: [(3, 6), (4, 5)], 3: [(1, 5), (2, 6)], 4: [(1, 6), (2, 5)], 5: [(1, 3), (2, 4)], 6: [(1, 4), (2, 3)]}


def R(y, v):
    for a, b in cyc[y]:
        if v == a:
            return b
        if v == b:
            return a
    return v


opX = [[R(j + 1, i + 1) - 1 for j in range(6)] for i in range(6)]
check("X satisfies the quandle axioms", is_quandle(6, opX))
T = [(i, j) for i in range(4) for j in range(i + 1, 4)]


def tr(t):
    p = list(range(4))
    p[t[0]], p[t[1]] = p[t[1]], p[t[0]]
    return tuple(p)


P = [tr(t) for t in T]
mul4 = lambda p, q: tuple(p[q[i]] for i in range(4))
opT = [[P.index(mul4(mul4(P[j], P[i]), P[j])) for j in range(6)] for i in range(6)]  # transpositions are involutions
isos = [f for f in itertools.permutations(range(6)) if all(f[opX[a][b]] == opT[f[a]][f[b]] for a in range(6) for b in range(6))]
check("X is isomorphic to the transpositions of S4 under conjugation", len(isos) > 0)
print(f"   {len(isos)} isomorphisms (= |Aut|, 24 expected for S4 acting by conjugation)")
check("X is not medial", not is_medial(6, opX))
check("the right translations of X are pairwise distinct, so Ret(X) = X", len({tuple(opX[i][j] for i in range(6)) for j in range(6)}) == 6)
# control: a table with one right translation altered is not isomorphic to the transposition class
bad = [row[:] for row in opX]
bad[2][0], bad[4][0] = bad[4][0], bad[2][0]
bad_isos = [f for f in itertools.permutations(range(6)) if all(f[bad[a][b]] == opT[f[a]][f[b]] for a in range(6) for b in range(6))]
check("control: an altered table is not isomorphic to the transposition class", len(bad_isos) == 0)

print(f"{'ALL PASS' if not fails else 'FAILED: ' + ', '.join(fails)}")
sys.exit(1 if fails else 0)
