```python
from itertools import combinations, combinations_with_replacement, product
from math import comb
from time import monotonic
import numpy as np
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

start = monotonic()
n = 27
V = range(n)
edges = list(combinations(V, 2))
I, J = np.array(edges).T
E = np.zeros((n, n), dtype=int)
E[I, J] = E[J, I] = np.arange(1, len(edges) + 1)
def e(i, j):
    return int(E[i, j])

cnf = []
top = 351
arc = {}
for i, j in edges:
    top += 1
    arc[i, j] = top
    for v in V:
        if v != i and v != j:
            cnf.append([-top if i < v < j else top, -e(i, v), -e(v, j)])
arc_clauses = len(cnf)

# P[t,i,j]: a blue t-path in [i,j], starting at i for odd t, at j for even t.
P = {}
for t in range(2, 9):
    for i, j in edges:
        if j - i + 1 < t:
            continue
        top += 1
        P[t, i, j] = top
        a, b = (i, j - 1) if t % 2 else (i + 1, j)
        if (t, a, b) in P:
            cnf.append([-P[t, a, b], top])
        c, d = (i + 1, j) if t % 2 else (i, j - 1)
        tail = [] if t == 2 else [-P[t - 1, c, d]]
        cnf.append([e(i, j), *tail, top])
for i, j in edges:
    if j - i >= 8:
        cnf.append([e(i, j), -P[8, i + 1, j]])
ap_clauses = len(cnf) - arc_clauses

for i in V:
    degree = CardEnc.atmost([e(i, j) for j in V if i != j], bound=16,
                            top_id=top, encoding=EncType.seqcounter)
    cnf.extend(degree.clauses)
    top = degree.nv
print("unrestricted CNF: edge bits, variables, arc/AP/degree clauses:",
      351, top, arc_clauses, ap_clauses, len(cnf)-arc_clauses-ap_clauses,
      flush=True)

# Rank phase hints only. No seed edge becomes a clause or an assumption.
def blue_counts(R, flags=False):
    B = np.triu(1 - R, 1)
    A = np.triu(np.ones((n, n), dtype=np.int64))
    layers = {}
    for t in range(2, 9):
        Z = np.zeros_like(A)
        if t % 2:
            Z[:-1] = B[:-1] * A[1:]
            A = Z.cumsum(axis=1)
        else:
            Z[:, 1:] = B[:, 1:] * A[:, :-1]
            A = Z[::-1].cumsum(axis=0)[::-1]
        if flags:
            layers[t] = A != 0
    return int((B[:-1] * A[1:]).sum()), layers

def matrix(bits):
    R = np.zeros((n, n), dtype=np.int64)
    R[I, J] = R[J, I] = np.frombuffer(bits, dtype=np.uint8)
    return R

pool = {}
def submit(R, source):
    bits = R[I, J].astype(np.uint8).tobytes()
    if bits not in pool:
        pool[bits] = (blue_counts(R)[0], source)

s24 = ("000000111111111111001100000000000101111111111000011111111111100110000000"
       "000101111111110011111111111100110000010111111111111111111111111001100000"
       "000011111111000110011111111001100111111110000000111111010010111111000000"
       "110010000011001000111101001111010011001011001000000000000000")
assert len(s24) == comb(24, 2)
R24 = np.zeros((24, 24), dtype=np.int64)
u, v = np.triu_indices(24, 1)
R24[u, v] = R24[v, u] = list(map(int, s24))
for dup in combinations_with_replacement(range(24), 3):
    w = sorted([*range(24), *dup])
    submit(R24[np.ix_(w, w)], "clones:" + str(dup))

T = np.ones((8, 8), dtype=np.int64)
for i, j in product(range(8), repeat=2):
    if i//2 == j//2 or tuple(sorted((i, j))) in {
        (0, 2), (3, 4), (5, 7), (0, 6), (1, 6), (1, 7)
    }:
        T[i, j] = 0
for L in range(3, 9):
    for x, q, u, w in product(range(3, L+1), range(3, 12-L),
                              range(1, 8), range(1, 8)):
        if x+u > 8 or w > u or q > w:
            continue
        sizes = (x, L-x, u, 8-u, w, 8-w, 11-L-q, q)
        for flip in product(range(2), repeat=4):
            order = [2*b+(j ^ flip[b]) for b in range(4) for j in range(2)]
            z = [a for a in order for _ in range(sizes[a])]
            submit(T[np.ix_(z, z)], "blocks:" + str((sizes, flip)))

ranked = sorted(pool, key=lambda b: pool[b])
best = ranked[0]
print("distinct hints, best AP9 count, source:", len(pool), *pool[best],
      flush=True)
print("best hint (lex, 1=red):", ''.join(map(str, best)), flush=True)

def verify(bits):
    R = matrix(bits).tolist()
    red = sum(R[a][b] and R[b][c] and R[c][d] and R[d][a]
              for a,b,c,d in combinations(V, 4))
    blue = sum(not (R[a][i] or R[i][b] or R[b][h] or R[h][c] or
                    R[c][g] or R[g][d] or R[d][f] or R[f][m])
               for a,b,c,d,m,f,g,h,i in combinations(V, 9))
    print("direct counts MC4, AP9 and tuple totals:", red, blue,
          comb(n, 4), comb(n, 9), flush=True)
    return red, blue

def phases(bits):
    R = matrix(bits)
    _, layers = blue_counts(R, True)
    p = [h if bit else -h for h, bit in enumerate(bits, 1)]
    for (i, j), h in arc.items():
        inner_common = np.any(R[i, i+1:j] & R[j, i+1:j])
        p.append(-h if inner_common else h)
    p.extend(h if layers[t][i,j] else -h for (t,i,j), h in P.items())
    return p

if pool[best][0] == 0:
    assert verify(best) == (0, 0)
    print("verified 27-vertex avoider", flush=True)
else:
    # Diversity among equally good or near-equal hints.
    seeds = [best]
    for b in ranked[1:]:
        if all(sum(x != y for x, y in zip(b, c)) >= 15 for c in seeds):
            seeds.append(b)
        if len(seeds) == 10:
            break
    solved = False
    for run in range(30):
        if monotonic() - start > 240:
            break
        name = ("cadical195", "g4", "m22")[run % 3]
        with Solver(name=name, bootstrap_with=cnf) as sat:
            sat.set_phases(phases(seeds[run % len(seeds)]))
            sat.conf_budget(18000 if run < len(seeds) else 45000)
            result = sat.solve_limited()
            print("run, solver, status, conflicts:", run, name, result,
                  sat.accum_stats()["conflicts"], flush=True)
            if result is True:
                positive = set(h for h in sat.get_model() if h > 0)
                bits = bytes(int(h in positive) for h in range(1, 352))
                print("SAT lex bits (1=red):", ''.join(map(str, bits)), flush=True)
                assert verify(bits) == (0, 0)
                solved = True
                break
            if result is False:
                print("unrestricted UNSAT returned; independent proof check needed")
                break
    if not solved:
        print("No verified SAT certificate in this run.")
```
