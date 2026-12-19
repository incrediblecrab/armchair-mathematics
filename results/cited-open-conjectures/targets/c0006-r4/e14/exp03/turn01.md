```python
from itertools import combinations
from threading import Timer
from hashlib import sha256
import numpy as np
from pysat.solvers import Glucose4, Minisat22
from pysat.card import CardEnc, EncType

n = 31
pairs = list(combinations(range(n), 2))
E = {e: t for t, e in enumerate(pairs, 1)}  # positive literal = blue
L = len(E)
ii, jj = np.array(pairs).T

def matrices(mask):
    B = np.zeros((n, n), dtype=np.int64)
    B[ii, jj] = np.unpackbits(
        np.frombuffer(mask.to_bytes((L + 7) // 8, "little"), dtype=np.uint8),
        bitorder="little", count=L)
    return B, np.triu(1 - B, 1)

def defects(mask, witness=False):
    B, A = matrices(mask)
    blue = B * (B.cumsum(0) - B) * (B.cumsum(1) - B)
    red = A * np.linalg.matrix_power(A, 10)
    bc, rc = int(blue.sum()), int(red.sum())
    if not witness:
        return bc + rc, rc
    if bc:
        i, j = np.argwhere(blue)[0]
        a = int(np.flatnonzero(B[:i, j])[0])
        b = int(np.flatnonzero(B[i, :j])[0])
        return [(a, j), (i, j), (i, b)]
    if rc:
        i, j = map(int, np.argwhere(red)[0])
        edges = [(i, j)]
        for d in range(9, 0, -1):
            h = int(np.flatnonzero(np.linalg.matrix_power(A, d)[i] * A[:, j])[0])
            edges.append((h, j))
            j = h
        return edges + [(i, j)]
    return []

def certificate(mask):
    redmask = ((1 << L) - 1) ^ mask
    def r(i, j):
        return (redmask >> (E[i, j] - 1)) & 1
    ap = sum(not (r(a, d) or r(b, d) or r(b, c))
             for a, b, c, d in combinations(range(n), 4))
    p = [[int(i == j) for j in range(n)] for i in range(n)]
    for _ in range(10):
        p = [[sum(p[i][h] for h in range(i, j) if r(h, j))
              for j in range(n)] for i in range(n)]
    mc = sum(p[i][j] for i, j in pairs if r(i, j))
    print("red_mask_lex_lsb", format(redmask, "x"), "red_edges", redmask.bit_count(),
          "increasing_10_edge_red_paths", sum(map(sum, p)),
          "red_MC11", mc, "blue_AP4", ap, flush=True)
    assert (mc, ap) == (0, 0)

# Repairing the band here only selects phases; it adds no edge constraints.
band = sum(1 << (v - 1) for (i, j), v in E.items() if j - i <= 2)
best = (defects(band), band)
layer, seen = [band], {band}
for _ in range(14):
    candidates = []
    for m in layer:
        for edge in defects(m, witness=True):
            z = m ^ (1 << (E[edge] - 1))
            if z not in seen:
                seen.add(z)
                candidates.append((defects(z), z))
    if not candidates:
        break
    candidates.sort()
    best = min(best, candidates[0])
    if best[0][0] == 0:
        break
    layer = [m for _, m in candidates[:64]]
seed = best[1]
print("phase_seed_defects(total,red)", best[0], flush=True)
if not best[0][0]:
    certificate(seed)

B, A = matrices(seed)
F = []
phases = [v if B[i, j] else -v for (i, j), v in E.items()]
def fresh(value):
    v = len(phases) + 1
    phases.append(v if value else -v)
    return v

def disjunction(x, y, value):
    z = fresh(value)
    F.extend([[-x, z], [-y, z], [x, y, -z]])
    return z

# Row/column prefixes. A blue row i with f(i)<j must be the least
# blue row in column j; rows whose first blue is j are unrestricted.
H, V = {}, {}
for (i, j), b in E.items():
    H[i, j] = b if j == i + 1 else disjunction(
        H[i, j-1], b, B[i, :j+1].any())
    V[i, j] = b if i == 0 else disjunction(
        V[i-1, j], b, B[:i+1, j].any())
    if i and j > i + 1:
        F.append([-b, -H[i, j-1], -V[i-1, j]])

# Forward implications suffice: every actual d-edge path forces its flag,
# and the exact reachability flags extend every avoiding edge assignment.
prev = {e: -b for e, b in E.items()}
for d in range(2, 11):
    power = np.linalg.matrix_power(A, d)
    cur = {}
    for i in range(n - 10):
        for j in range(i + d, n - (10 - d)):
            if d < 10:
                z = cur[i, j] = fresh(power[i, j] != 0)
            else:
                z = E[i, j]  # a ten-edge path forces a blue closing edge
            for h in range(i + d - 1, j):
                F.append([-prev[i, h], E[h, j], z])
    prev = cur

# This particular 11-tuple is a redundant cycle clause, not a band assumption.
F.append([E[i, i+3] for i in range(0, 30, 3)] + [E[0, 30]])

# Every red neighbourhood, ordered cyclically after its centre, has at
# most nine path ranks; each rank is a blue clique of size at most three.
top = len(phases)
for i in range(n):
    incident = [E[min(i, j), max(i, j)] for j in range(n) if j != i]
    enc = CardEnc.atleast(incident, bound=3, top_id=top, encoding=EncType.seqcounter)
    F.extend(enc.clauses)
    top = enc.nv

print("unrestricted_CNF", top, "variables", len(F), "clauses", flush=True)
with Glucose4(bootstrap_with=F, with_proof=True) as s:
    s.set_phases(phases)
    timer = Timer(140, s.interrupt)
    timer.start()
    try:
        result = s.solve_limited(expect_interrupt=True)
    finally:
        timer.cancel()
    print("SAT_status", result, "stats", s.accum_stats(), flush=True)
    if result is True:
        positive = set(s.get_model())
        certificate(sum(1 << (v-1) for v in E.values() if v in positive))
    elif result is False:
        proof = s.get_proof()

if result is False:
    digest, additions = sha256(), 0
    with Minisat22(bootstrap_with=F) as checker:
        for line in proof:
            digest.update((line + "\n").encode())
            if line.startswith("d"):
                continue  # retaining clauses is sound for RUP
            literals = list(map(int, line.split()))
            assert literals[-1] == 0
            clause = literals[:-1]
            assert not checker.propagate(assumptions=[-x for x in clause])[0], additions
            checker.add_clause(clause)
            additions += 1
        assert not checker.propagate()[0], "no final root conflict"
    print("checked_UNSAT", "RUP_additions", additions, "proof_sha256", digest.hexdigest())
```
