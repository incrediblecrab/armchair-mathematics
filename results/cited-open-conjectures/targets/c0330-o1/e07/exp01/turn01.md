```python
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, combinations_with_replacement
from math import comb
from pysat.card import CardEnc
from pysat.formula import IDPool
from pysat.solvers import Solver

def card(S, P, xs, bound, lower=False, guard=()):
    if lower:
        xs, bound = [-x for x in xs], len(xs) - bound
    if bound < 0:
        S.add_clause(list(guard))
    elif bound < len(xs):
        for clause in CardEnc.atmost(lits=xs, bound=bound, vpool=P).clauses:
            S.add_clause(list(guard) + clause)

def row_edges(d, P):
    return {(i, j): P.id() for i, j in combinations(range(d), 2)}

# Same mask vector (empty, empty, A, A), all labelled H-edges free.
# On four vertices, degree exactly two forces H to be C4.
with Solver(name="g4") as S:
    P = IDPool()
    E = row_edges(4, P)
    for i in range(4):
        xs = [v for ij, v in E.items() if i in ij]
        card(S, P, xs, 2)
        card(S, P, xs, 2, lower=True)
    control = [S.solve(assumptions=[sign * E[2, 3]]) for sign in (1, -1)]
    assert control == [True, True]
    print("C4 marked rows: adjacent and opposite realizable:", control, flush=True)

def sats(m):
    # m <= 15, whereas a_8 = 22 and a_k increases thereafter.
    ans = {3: m // 2}
    if m >= 4:
        ans[4] = m // 2 if not m % 2 else (m + 3) // 2
    if m >= 5:
        ans[5] = (5*m + 1) // 6
    for k, ak in [(6, 10), (7, 14)]:
        if m >= ak:
            ans[k] = m - m // ak
    return ans

@lru_cache(None)
def multiplicities(num_types, d):
    return [tuple(vec.count(j) for j in range(num_types))
            for vec in combinations_with_replacement(range(num_types), d)]

def audit_H(s, J, alpha, masks, floor_deg, budgets, stats, passed, shape):
    # This is a joint exhaustive branching scheme: the prefix sets the mask
    # of each named row, and the suffix leaves EVERY labelled H-edge free.
    # No representative of an uncoloured H is fixed or canonicalized.
    L, d = s + 2, len(masks)
    root = L + d
    n = root + 1
    cols = (1 << L) - 1
    U = [0] * n                       # graph with all undecided H-edges present
    for i in range(L):
        U[i] = (cols & ~(J[i] | (1 << i))) | (1 << root)
    U[root] = cols
    for i, M in enumerate(masks, L):
        U[i] = (cols & ~M) | (((1 << d) - 1) << L) ^ (1 << i)
        for j in range(L):
            if not (M >> j) & 1:
                U[j] |= 1 << i

    P = IDPool()
    E = {(L+i, L+j): v for (i, j), v in row_edges(d, P).items()}
    def edge(i, j):
        return E.get((min(i, j), max(i, j)))

    def require_clique(S, u, v):
        # If uv is missing, choose s vertices forming a clique in the
        # ORIGINAL common neighbourhood of u,v, on the very same edge vars.
        common = U[u] & U[v]
        if alpha[common & cols] + ((common >> root) & 1) >= s:
            return
        guard = [edge(u, v)] if edge(u, v) else []
        if common.bit_count() < s:
            S.add_clause(guard)
            return
        pick = {i: P.id() for i in range(n) if (common >> i) & 1}
        card(S, P, list(pick.values()), s, lower=True, guard=guard)
        for i, a in pick.items():
            for endpoint in (u, v):
                e = edge(endpoint, i)
                if e:
                    S.add_clause([-a, e])
        for (i, a), (j, b) in combinations(pick.items(), 2):
            if not ((U[i] >> j) & 1):
                S.add_clause([-a, -b])
            elif edge(i, j):
                S.add_clause([-a, -b, edge(i, j)])

    limits = sorted(budgets, reverse=True)
    with Solver(name="g4") as S:
        card(S, P, list(E.values()), limits[0])
        for i, f in enumerate(floor_deg, L):
            card(S, P, [e for ij, e in E.items() if i in ij], f, lower=True)
        for i, j in combinations(range(L), 2):
            if (J[i] >> j) & 1:
                require_clique(S, i, j)
        if not S.solve():
            stats["UNSAT by J edges"] += 1
            return
        for i, M in enumerate(masks, L):
            for j in range(L):
                if (M >> j) & 1:
                    require_clique(S, i, j)
        if not S.solve():
            stats["UNSAT by masked pairs"] += 1
            return
        for i, j in E:
            require_clique(S, i, j)
        # Root-row pairs already have an s-clique, by the mask domain.
        assert all(alpha[cols & ~M] == s for M in masks)
        for ix, bound in enumerate(limits):
            if ix:
                card(S, P, list(E.values()), bound)
            if not S.solve():
                if not ix:
                    stats["UNSAT by row pairs"] += 1
                break
            model = set(S.get_model())
            for k in budgets[bound]:
                passed[k] += 1
                if passed[k] <= 3:
                    print("CLIQUE SCREEN SURVIVOR, not a certificate:",
                          dict(s=s, k=k, shape=shape, d=d, row_masks=masks,
                               H=[(i-L, j-L) for (i,j), e in E.items() if e in model]),
                          flush=True)

for s in range(4, 9):
    L = s + 2
    cols = (1 << L) - 1
    stats, entered, passed = Counter(), Counter(), Counter()
    # a,b,c outside columns of types 10,01,11. Swapping the two named
    # centers lets us take a>=b, before introducing ANY rows or H.
    for c in range(s + 1):
        for b in range((s-c)//2 + 1):
            a = s-b-c
            for linked in (0, 1):
                pairs = [(0, 1)] if linked else []
                for i, typ in enumerate([1]*a + [2]*b + [3]*c, 2):
                    pairs.extend((j, i) for j in (0, 1) if (typ >> j) & 1)
                if any(all(v in ij for ij in pairs) for v in range(L)):
                    continue
                J = [0] * L
                for i, j in pairs:
                    J[i] |= 1 << j
                    J[j] |= 1 << i
                assert all(J)
                h = len(pairs)
                R = max(X.bit_count() for X in J)
                stats["named-cover shapes"] += 1
                stats["shapes R<=4"] += int(R <= 4)
                alpha = [0] * (1 << L)
                for X in range(1, 1 << L):
                    bit = X & -X
                    rest = X ^ bit
                    alpha[X] = max(alpha[rest], 1+alpha[rest & ~J[bit.bit_length()-1]])
                assert alpha[cols] == s
                covers = [(1 << i) | (1 << j) for i,j in combinations(range(L), 2)
                          if alpha[cols ^ ((1 << i) | (1 << j))] == s]
                types = sorted({M for Q in covers for M in [0, Q, Q & -Q, Q ^ (Q & -Q)]})
                sizes = [M.bit_count() for M in types]
                active = [(j, [i for i,M in enumerate(types) if (M >> j) & 1])
                          for j in range(L) if any((M >> j) & 1 for M in types)]
                # For a masked j-row pair, x cannot be a witness vertex.
                # At most alpha[eligible columns] witnesses can be columns.
                floor = [max([M.bit_count()] +
                             [s-alpha[cols & ~(M | J[j])] for j in range(L) if (M >> j)&1])
                         for M in types]
                for d in range(R, 13):     # also audits R>4 inside the finite box
                    m = d+3
                    # b_H <= C(d+1,2)+h+q - [C(m,2)-sat(m,P_k)+1].
                    offset = {k: comb(d+1,2)+h-comb(m,2)+z-1 for k,z in sats(m).items()}
                    for count in multiplicities(len(types), d):
                        if any(sum(count[i] for i in ids) + J[j].bit_count() > d
                               for j, ids in active):
                            continue
                        q = sum(f*t for f,t in zip(count,sizes))
                        degsum = sum(f*t for f,t in zip(count,floor))
                        if any(f and t >= d for f,t in zip(count,floor)):
                            continue
                        budgets = defaultdict(list)
                        for k, off in offset.items():
                            if 2*(off+q) >= degsum:
                                budgets[off+q].append(k)
                                entered[k] += 1
                        if not budgets:
                            continue
                        stats["joint profiles"] += 1
                        masks = tuple(M for M,f in zip(types,count) for _ in range(f))
                        floor_deg = tuple(t for t,f in zip(floor,count) for _ in range(f))
                        audit_H(s,J,alpha,masks,floor_deg,budgets,stats,passed,(a,b,c,linked))
    print("s =",s, dict(stats), "profiles at strict threshold by k =",dict(sorted(entered.items())),
          "profiles passing ALL clique tests by k =",dict(sorted(passed.items())),flush=True)
print("COMPLETE", flush=True)
```
