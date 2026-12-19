```python
from itertools import combinations, product
from math import gcd
from time import monotonic
from collections import Counter
from pysat.formula import IDPool
from pysat.card import CardEnc
from pysat.solvers import Solver

def test(k, a, b, delta, seconds):
    d, n = k + 1, 4 * (k + 1)
    V = range(n)
    full = (1 << n) - 1
    pool = IDPool()
    cnf = []
    masks, arcs = {}, []
    heavy = [(0, 2), (0, 3), (1, 3)]
    reps = [(i*d, j*d) for i, j in heavy]

    def card(xs, bound, exact):
        enc = CardEnc.equals if exact else CardEnc.atmost
        cnf.extend(enc(lits=list(xs), bound=bound, vpool=pool).clauses)

    for i, j, h in product(range(4), range(4), range(d)):
        if i // 2 == j // 2:
            if i == j and h == 0:
                continue
            z = masks[i, j, h] = pool.id()
        elif ((i, j) in heavy and h == 0) or (i, j, h) == (2+a, b, delta):
            z = 0  # fixed present
        else:
            continue
        for t in range(d):
            arcs.append((i*d+t, j*d+(t+h) % d, z))

    for i in range(4):
        for coord, target in [(0, k + (i < 2)), (1, k + (i >= 2))]:
            zs = [e[2] for e in arcs if e[coord] == i*d]
            card([z for z in zs if z], target - zs.count(0), True)

    cuts = []
    for x, y in reps:
        L, S, R = ([pool.id() for v in V] for _ in range(3))
        cuts.append((L, S, R))
        for l, s, r in zip(L, S, R):
            cnf.extend(([l,s,r], [-l,-s], [-l,-r], [-s,-r]))
        cnf.extend(([L[x]], [R[y]]))
        card(S, k-1, True)
        cnf.extend(([L[v] for v in V if v != x], [R[v] for v in V if v != y]))
        for u, v, z in arcs:
            if (u, v) != (x, y):
                cnf.append([-L[u], -R[v]] + ([-z] if z else []))

    # Lemma 2.1: only disjointness at the two shared endpoints, not
    # periodicity of any separator or either of its shores.
    for v in V:
        cnf.extend(([-cuts[0][2][v], -cuts[1][2][v]],
                    [-cuts[1][0][v], -cuts[2][0][v]]))

    def reach(adj, live, root):
        seen = root
        todo = root
        while todo:
            bit = todo & -todo
            todo ^= bit
            new = adj[bit.bit_length()-1] & live & ~seen
            todo |= new
            seen |= new
        return seen

    def vertices(bits):
        return [v for v in V if bits >> v & 1]

    def translate(bits, t):
        return sum(1 << ((v // d)*d + (v % d+t) % d) for v in vertices(bits))

    bad_models = learned = 0
    start = monotonic()
    with Solver(name='cadical195', bootstrap_with=cnf) as sol:
        while monotonic() - start < seconds:
            sol.conf_budget(2000)
            ok = sol.solve_limited()
            if ok is None:
                continue
            if not ok:
                return ('UNSAT', bad_models, learned)
            model = set(sol.get_model())
            edges = {(u,v) for u,v,z in arcs if not z or z in model}
            out = [0]*n
            inc = [0]*n
            for u,v in edges:
                out[u] |= 1 << v
                inc[v] |= 1 << u
            degrees = [(inc[v].bit_count(), out[v].bit_count()) for v in V]
            assert degrees == [(k,k+1)]*(2*d) + [(k+1,k)]*(2*d)

            new_clauses = set()
            checked = [0]*k
            for size in range(k):
                for deleted in combinations(V, size):
                    live = full ^ sum(1 << v for v in deleted)
                    root = live & -live
                    checked[size] += 1
                    for rev, adj in enumerate((out, inc)):
                        seen = reach(adj, live, root)
                        if seen == live:
                            continue
                        L, R = (live ^ seen, seen) if rev else (seen, live ^ seen)
                        crossing = {z for u,v,z in arcs if (L >> u & 1) and (R >> v & 1)}
                        assert 0 not in crossing and crossing.isdisjoint(model)
                        new_clauses.add(tuple(sorted(crossing)))
                    if len(new_clauses) >= 24:
                        break
                if new_clauses:
                    break
            if new_clauses:
                bad_models += 1
                learned += len(new_clauses)
                for c in sorted(new_clauses):
                    sol.add_clause(list(c))
                continue

            witnesses = [tuple(sum(1 << v for v in V if side[v] in model)
                               for side in cut) for cut in cuts]
            for u, v in edges:
                if out[u].bit_count() == k:
                    L, S = 1 << u, out[u] ^ (1 << v)
                    R = full ^ (L | S)
                elif inc[v].bit_count() == k:
                    R, S = 1 << v, inc[v] ^ (1 << u)
                    L = full ^ (R | S)
                else:
                    idx = heavy.index((u//d,v//d))
                    assert u % d == v % d
                    L,S,R = (translate(side, u % d) for side in witnesses[idx])
                assert L & R == L & S == R & S == 0 and L | S | R == full
                assert S.bit_count() < k and L >> u & 1 and R >> v & 1
                assert {(i,j) for i,j in edges if L >> i & 1 and R >> j & 1} == {(u,v)}
            return ('CERTIFIED', dict(k=k, d=d, reverse=(2+a,b,delta),
                classes=['P1','P2','Q1','Q2'],
                internal_shift_masks={(i,j):sum(1 << h for h in range(d)
                    if masks.get((i,j,h)) in model) for i,j in product(range(4), repeat=2)
                    if i//2 == j//2},
                degree_pairs=dict(Counter(degrees)), strong_deletions_by_size=checked,
                arcs_with_verified_sole_crossing=len(edges),
                representative_LSR=[[vertices(side) for side in w] for w in witnesses]))
    return ('UNRESOLVED', bad_models, learned)

# Multiplication of every subscript by a unit identifies shifts of equal gcd.
# Reversal followed by P1<->Q2, P2<->Q1 identifies (a,b) with (1-b,1-a)
# and negates delta. No action on cuts is required in either reduction.
for k in (3,4,5):
    d = k + 1
    shifts = sorted({next(h for h in range(d) if gcd(h,d) == g)
                     for g in {gcd(j,d) for j in range(d)}})
    for a,b in [(0,0),(0,1),(1,0)]:
        for delta in shifts:
            ans = test(k,a,b,delta,8)
            print((k,a+1,b+1,delta), ans, flush=True)
```
