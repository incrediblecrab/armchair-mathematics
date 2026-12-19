```python
from itertools import combinations
from collections import Counter
from pysat.formula import IDPool
from pysat.solvers import Solver

# Turn 1 excludes ANY 3+5 witness, even if its missing pair has distance two:
# the two nonendpoints on the three-side are degree-five twins. Thus every
# H-nonedge needs at least two common neighbors. If it has only two, the
# profile table forces them into different singleton parts, so they are adjacent.
#
# Root at 0, with d neighbors B, and distinguish one nonneighbor y (row 0).
# B can be permuted so the distinguished pair has either its first three
# columns occupied, or its first two occupied with an H-edge between them.
def root_search(d, case):
    ids, cnf = IDPool(), []
    rows = [[ids.id() for _ in range(d)] for _ in range(15-d)]
    for row in rows:
        for keep in combinations(row, d-1):
            cnf.append(list(keep))  # at least two common neighbors
    for j, col in enumerate(zip(*rows)):
        cap = 4 - int(case == "adjacent" and j < 2)
        for sub in combinations(col, cap+1):
            cnf.append([-x for x in sub])
    fixed = {"three": 3, "adjacent": 2, "base": 0}[case]
    cnf.extend([[x] for x in rows[0][:fixed]])

    # Lex-sort the indistinguishable non-root rows, keeping y distinguished.
    for a, b in zip(rows[1:], rows[2:]):
        prefix = []
        for x, z in zip(a, b):
            cnf.append(prefix + [-x, z])
            p = ids.id()
            cnf.extend((prefix + [x, z, p], prefix + [-x, -z, p]))
            prefix = [-p]
    with Solver(name="g4", bootstrap_with=cnf) as s:
        ok = s.solve()
        ans = "SAT" if ok else "UNSAT"
        if ok:
            m = set(s.get_model())
            ans += " row sums=" + str(sorted(sum(x in m for x in r) for r in rows))
        return ans

for d in (3, 4, 5):
    for case in ("base", "three", "adjacent"):
        print("root degree", d, "case", case, root_search(d, case), flush=True)

# Test the tight diameter-two example independently from the Tutte reasoning.
# Vertices are 4-bit integers; H joins differences of weight 1 or 4.
V, full = range(16), 65535
D = {1, 2, 4, 8, 15}
G = [sum(1 << j for j in V if i != j and (i ^ j) not in D) for i in V]
edges = [(i,j) for i,j in combinations(V, 2) if G[i] >> j & 1]
P = [0]*65536
P[0] = 1
halves = []
for m in range(1, 65536):
    n = m.bit_count()
    if n % 2 or n > 8:
        continue
    a = m & -m
    r = m ^ a
    q = G[a.bit_length()-1] & r
    while q:
        b = q & -q
        P[m] += P[r ^ b]
        q ^= b
    if n == 8:
        halves.append(m)
witnessed = {}
for i,j in edges:
    pair = (1 << i) | (1 << j)
    for m in halves:
        if m & pair == pair and P[full ^ m] and P[m] == P[m ^ pair] > 0:
            witnessed[i,j] = (m, P[m], P[full ^ m])
            break
print("tight example: delta(G), edges, eight-sets, positivity mismatches, forced edges:",
      min(v.bit_count() for v in G), len(edges), len(halves),
      sum(bool(P[m]) != bool(P[full ^ m]) for m in halves), len(witnessed))
i,j = edges[0]
pair = (1 << i) | (1 << j)
deleted = [P[m] - (P[m ^ pair] if m & pair == pair else 0) for m in halves]
print("delete", (i,j), "minimum residual PM count", min(deleted),
      "unmatchable eight-sets", deleted.count(0))
print("original eight-set matching-count histogram", sorted(Counter(P[m] for m in halves).items()))
```
