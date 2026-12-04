```python
from itertools import combinations, product
from pathlib import Path
from tempfile import mkdtemp
from time import monotonic
from math import comb
from hashlib import sha256
import gzip

from pysat.card import CardEnc, EncType
from pysat.formula import CNF, IDPool
from pysat.solvers import Glucose4

start = monotonic()
out = Path(mkdtemp(prefix="mc8-ap5-n29-", dir=".")).resolve()
n = 29
V = range(n)
pairs = list(combinations(V, 2))
R = {p: t for t, p in enumerate(pairs, 1)}
pool = IDPool(start_from=1 + len(R))
F = CNF()

# P[q,i,h] is forced by any increasing red q-vertex path from i to h.
# An endpoint is needed only if at least 8-q larger vertices remain.
P = {(2, i, h): r for (i, h), r in R.items()}
for q in range(3, 8):
    for h in range(q - 1, n - (8 - q)):
        for i in range(h - q + 2):
            z = P[q, i, h] = pool.id()
            for m in range(i + q - 2, h):
                F.append([-P[q - 1, i, m], -R[m, h], z])
for (q, i, h), z in P.items():
    if q == 7:
        for j in range(h + 1, n):
            F.append([-z, -R[h, j], -R[i, j]])

# U[b,e] is forced by a blue ae with a<b.
# W[b,d] is forced by a blue cd with b<c<d.
U, W = {}, {}
for b, j in pairs:
    if b:
        U[b, j] = pool.id()
        for a in range(b):
            F.append([R[a, j], U[b, j]])
    if b + 1 < j:
        W[b, j] = pool.id()
        for c in range(b + 1, j):
            F.append([R[c, j], W[b, j]])
for b, d, e in combinations(V, 3):
    if b and b + 1 < d:
        F.append([R[b, d], R[b, e], -W[b, d], -U[b, e]])

# Red neighbourhoods in cyclic order from their centre have no red MP7.
# Their six path-rank classes are blue cliques of size at most four.
for v in V:
    blue = [-r for p, r in R.items() if v in p]
    F.extend(CardEnc.atleast(blue, bound=4, vpool=pool,
                             encoding=EncType.seqcounter).clauses)

# Redundant clauses from actual tuples, for propagation near the band.
for a, b, c, d, e in combinations(V, 5):
    if e - a <= 9:
        F.append([R[a, e], R[b, e], R[b, d], R[c, d]])
for gaps in product((3, 4, 5), repeat=7):
    for i in range(n - sum(gaps)):
        s = [i]
        for gap in gaps:
            s.append(s[-1] + gap)
        F.append([-R[x, y] for x, y in zip(s, s[1:])] + [-R[s[0], s[-1]]])

anchor = list(range(0, 29, 4))
edges = list(zip(anchor, anchor[1:])) + [(0, 28)]
cycle = [R[p] for p in edges]
F.to_file(str(out / "base.cnf"))
print("directory", out, "variables", F.nv, "clauses", len(F.clauses),
      "branch edge IDs", cycle, flush=True)

def certify(model, t):
    positives = set(l for l in model if l > 0)
    mask = sum(1 << i for i in range(len(pairs)) if i + 1 in positives)
    A = [[False] * n for _ in V]
    for i, (x, y) in enumerate(combinations(V, 2)):
        A[x][y] = bool((mask >> i) & 1)
    mc = sum(A[a][h] and A[a][b] and A[b][c] and A[c][d] and
             A[d][e] and A[e][f] and A[f][g] and A[g][h]
             for a, b, c, d, e, f, g, h in combinations(V, 8))
    ap = sum(not (A[a][e] or A[b][e] or A[b][d] or A[c][d])
             for a, b, c, d, e in combinations(V, 5))
    assert all(A[x][y] for x, y in edges[:t]) and not A[edges[t][0]][edges[t][1]]
    print("SAT branch", t+1, "red mask", format(mask, "x"), "red edges", mask.bit_count(),
          "MC8", mc, "/", comb(n, 8), "AP5", ap, "/", comb(n, 5), flush=True)
    assert (mc, ap) == (0, 0)
    (out / "red-mask.hex").write_text(format(mask, "x") + "\n")

for t in range(8):
    if monotonic() - start > 240:
        print("stopped before branch", t + 1, flush=True)
        break
    units = cycle[:t] + [-cycle[t]]
    with Glucose4(bootstrap_with=F.clauses, with_proof=True) as S:
        for u in units:
            S.add_clause([u])
        S.set_phases([r if j-i >= 4 else -r for (i, j), r in R.items()])
        S.conf_budget(18000)
        result = S.solve_limited()
        print("branch", t+1, "units", units, "answer", result,
              "conflicts", S.accum_stats()["conflicts"], flush=True)
        if result is True:
            certify(S.get_model(), t)
            break
        if result is False:
            proof = ("\n".join(S.get_proof()) + "\n").encode()
            (out / f"branch{t+1}.drat.gz").write_bytes(gzip.compress(proof))
            print("unchecked proof", t+1, "sha256", sha256(proof).hexdigest(),
                  flush=True)
```
