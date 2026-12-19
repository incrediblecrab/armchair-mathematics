```python
from itertools import combinations, product, permutations
from time import monotonic
from threading import Timer
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType
from pysat.solvers import Minisat22

V = tuple(range(16))
P, Q, R = V[:7], V[7:14], V[14:]
a, b = R
F = set(permutations(P[:3], 2)) | set(permutations(Q[:3], 2))
F.update([(0, 7), (1, a), (a, 8), (2, b), (b, 9)])
A = {(i, j) for i in V for j in V if i != j
     and (i not in P or j not in Q or (i, j) == (0, 7))}
A = {e for e in A if e in F or (e[0] not in P[:3] and e[1] not in Q[:3])}
H = sorted((i, j) for i, j in A if i not in P and j not in Q)
pool = IDPool()
arc = {e: pool.id(('arc', e)) for e in sorted(A)}
C = [[arc[e]] for e in sorted(F)]

def card(lits, kind, n):
    return getattr(CardEnc, kind)(lits=list(lits), bound=n, vpool=pool,
                                 encoding=EncType.seqcounter).clauses

for i in V:
    for edges, d in [([arc[e] for e in sorted(A) if e[0] == i], 3 if i in P else 4),
                     ([arc[e] for e in sorted(A) if e[1] == i], 3 if i in Q else 4)]:
        C.extend(card(edges, 'equals', d))

# Directed cut conditions inside P toward p0 and inside Q away from q0.
for part in (P, Q):
    for k in range(1, 7):
        for t in combinations(part[1:], k):
            T = set(t)
            C.append([arc[i, j] for i, j in sorted(A) if i in part and j in part
                      and ((i in T and j not in T) if part == P else
                           (i not in T and j in T))])

active, X, Y = {}, {}, {}
for e in H:
    u, v = e
    g = active[e] = pool.id(('select', e))
    x = X[e] = [pool.id(('X', e, i)) for i in V]
    y = Y[e] = [pool.id(('Y', e, i)) for i in V]
    s = [pool.id(('S', e, i)) for i in V]
    C.extend([[-g, arc[e]], [-g, x[u]], [-g, y[v]]])
    for i in V:
        C.extend([[-g, x[i], y[i], s[i]], [-x[i], -y[i]],
                  [-x[i], -s[i]], [-y[i], -s[i]], [-x[i], g], [-y[i], g], [-s[i], g]])
    C.extend(card(s, 'atmost', 2))
    for f in sorted(A - {e}):
        i, j = f
        clause = [-x[i], -y[j]]
        C.append(clause if f in F else clause + [-arc[f]])
    # A two-vertex X={u,w} forces w to have outdegree three and w->u:
    # if u is in Q, the only possible such arc is p0->q0. Dual for Y.
    C.append([-g] + [x[i] for i in V if i != u])
    C.append([-g] + [y[i] for i in V if i != v])
    if u in Q[1:]:
        for w in V:
            if w != u:
                C.append([-g, -x[w]] + [x[i] for i in V if i not in (u, w)])
    if v in P[1:]:
        for w in V:
            if w != v:
                C.append([-g, -y[w]] + [y[i] for i in V if i not in (v, w)])

for e, f in combinations(H, 2):
    if e[1] == f[1]:
        C.extend([[-X[e][i], -X[f][i]] for i in V])
    if e[0] == f[0]:
        C.extend([[-Y[e][i], -Y[f][i]] for i in V])

# Symmetry: sort the four unplanted P heads by their sets of heavy tails;
# independently sort the four unplanted Q tails by neighbors among the
# already distinguished heads only. Ties remain unrestricted.
def lex_ge(lhs, rhs):
    eq = None
    for l, r in zip(lhs, rhs):
        prefix = [] if eq is None else [-eq]
        C.append(prefix + [l, -r])
        nxt = pool.id()
        C.extend([prefix + [-l, -r, nxt], prefix + [l, r, nxt]])
        eq = nxt

for j in range(3, 6):
    lex_ge([arc[i, j] for i in Q+R], [arc[i, j+1] for i in Q+R])
# Use only distinguished heads here so this sorting can be done FIRST.
for i in range(10, 13):
    lex_ge([arc[i, j] for j in P[:3]+R], [arc[i+1, j] for j in P[:3]+R])

U = (1 << 16) - 1
deletions = [sum(1 << i for i in s)
             for k in range(3) for s in combinations(V, k)]
def reach(rows, live, root):
    seen = todo = 1 << root
    while todo:
        t = todo & -todo
        todo -= t
        new = rows[t.bit_length()-1] & live & ~seen
        todo |= new
        seen |= new
    return seen

def inspect(edges):
    out = [0]*16
    inc = [0]*16
    for i, j in edges:
        out[i] |= 1 << j
        inc[j] |= 1 << i
    assert F <= edges <= A and len(edges) == 57
    assert [z.bit_count() for z in out] == [3]*7+[4]*9
    assert [z.bit_count() for z in inc] == [4]*7+[3]*7+[4]*2
    assert len(set(H) & edges) == 16
    bad = set()
    for s in deletions:
        live = U ^ s
        root = (live & -live).bit_length()-1
        for rows, reverse in ((out, False), (inc, True)):
            side = reach(rows, live, root)
            if side != live:
                other = live ^ side
                x, y = (other, side) if reverse else (side, other)
                bad.add(tuple(arc[i,j] for i,j in sorted(A)
                              if (x >> i) & (y >> j) & 1))
    if bad:
        return bad, None, out
    wit = {}
    for i, j in sorted(edges & set(H)):
        out[i] ^= 1 << j
        for s in deletions:
            if s & ((1 << i) | (1 << j)):
                continue
            x = reach(out, U ^ s, i)
            if not (x >> j) & 1:
                wit[i,j] = (s, x)
                break
        out[i] ^= 1 << j
    return bad, wit, out

# Each score constraint is separately switchable, including the target 16.
level = {}
for k in range(1, 17):
    g = level[k] = pool.id()
    C.extend([[-g] + c for c in card(active.values(), 'atleast', k)])

print("base", len(A), "possible arcs;", len(H), "possible heavy arcs;",
      len(C), "clauses;", len(deletions), "deletions", flush=True)
for ab, ba in product((0, 1), repeat=2):
    end = monotonic() + 56
    best, models, learned, upper = -1, 0, 0, 16
    with Minisat22(bootstrap_with=C) as sol:
        sol.add_clause([arc[a,b] if ab else -arc[a,b]])
        sol.add_clause([arc[b,a] if ba else -arc[b,a]])
        target = 0
        tried_full = False
        while monotonic() < end and best < upper:
            budget = min(end-monotonic(), 8 if target == 16 and not tried_full else 13)
            if budget <= 0.02:
                break
            if target == 16:
                tried_full = True
            timer = Timer(budget, sol.interrupt)
            timer.start()
            try:
                ans = sol.solve_limited(assumptions=[level[target]] if target else [],
                                        expect_interrupt=True)
            finally:
                timer.cancel()
                timer.join()
                sol.clear_interrupt()
            if ans is False:
                upper = min(upper, target-1)
                print("UNSAT", (ab,ba), "score >=", target, flush=True)
                target = max(best+1, (best+upper+1)//2)
            elif ans is None:
                target = max(0, best+1)
            else:
                pos = set(sol.get_model())
                edges = {e for e in A if arc[e] in pos}
                models += 1
                bad, wit, rows = inspect(edges)
                if bad:
                    for cut in bad:
                        sol.add_clause(list(cut))
                    learned += len(bad)
                    continue
                score = len(wit)
                assert score >= target
                if score > best:
                    best = score
                    print("INC", (ab,ba), score, "outmasks", rows,
                          "heavy (tail,head):(S_mask,X_mask)", wit, flush=True)
                target = upper if not tried_full else best+1
        print("SHARD", (ab,ba), "incumbent", best, "upper", upper,
              "models", models, "connectivity cuts installed", learned, flush=True)
```
