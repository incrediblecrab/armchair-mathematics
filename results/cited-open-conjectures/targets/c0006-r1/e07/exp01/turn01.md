```python
from itertools import combinations
from math import comb
from hashlib import sha256
from threading import Timer
from time import monotonic
from tempfile import mkdtemp
from pathlib import Path
from shutil import copyfileobj
from pysat.solvers import Glucose4, Minisat22

start = monotonic()
bits = "000011111111111110001000000001111111111110011111111111110101000011111111111111111111111111101010010001111111111000101111111111101011110111110000000111111000111111111000011111110111111111001111111000011110001111001010010101010000000"

def matrix(n, bits):
    assert len(bits) == comb(n, 2) and set(bits) <= {"0", "1"}
    m = [[0] * n for _ in range(n)]
    for (i, j), x in zip(combinations(range(n), 2), bits):
        m[i][j] = m[j][i] = int(x)
    return m

def counts(m):
    v = range(len(m))
    red = sum(1 for a,b,c,d,e in combinations(v, 5)
              if m[a][b] and m[b][c] and m[c][d] and m[d][e] and m[a][e])
    blue = sum(1 for a,b,c,d,e,f in combinations(v, 6)
               if not (m[a][f] or m[b][f] or m[b][e] or m[c][e] or m[c][d]))
    return red, blue

base = matrix(22, bits)
lower = counts(base)
print("N=22 counts:", lower, "denominators:", comb(22,5), comb(22,6), flush=True)
assert lower == (0, 0)
n = 23
V = range(n)
hints = []
for t in range(22):
    p = list(range(22))
    p.insert(t, t)
    m = [[base[i][j] for j in p] for i in p]
    r, b = counts(m)
    hints.append((r+b, t, r, b, m))
_, t, r, b, hint = min(hints, key=lambda x: x[:2])
print("Best blue-twin phase hint: original vertex", t+1, "counts", (r,b), flush=True)

F, phase = [], []
def var(value):
    x = len(phase) + 1
    phase.append(x if value else -x)
    return x

pairs = list(combinations(V, 2))
E = {(i,j): var(hint[i][j]) for i,j in pairs}  # positive = red
T = {}
for i,j in pairs:
    if j-i >= 2:
        T[i,j] = var(any(hint[i][h] and hint[h][j] for h in range(i+1,j)))
        for h in range(i+1,j):
            F.append([-E[i,h], -E[h,j], T[i,j]])
for i,j in pairs:
    for h in range(i+2,j-1):
        F.append([-E[i,j], -T[i,h], -T[h,j]])

# P[b,f]: some a<b has blue af. Q[c,e]: some c<d<e has blue cd.
P, Q = {}, {}
for b,f in pairs:
    if b:
        x = P[b,f] = var(any(not hint[a][f] for a in range(b)))
        F.append([E[b-1,f], x])
        if b > 1:
            F.append([-P[b-1,f], x])
for c,e in pairs:
    if e-c >= 2:
        x = Q[c,e] = var(any(not hint[c][d] for d in range(c+1,e)))
        F.append([E[c,e-1], x])
        if e-c > 2:
            F.append([-Q[c,e-1], x])

O, I = {}, {}
for b in range(n-1, 0, -1):
    for e in range(n-2, b+2, -1):
        outer = any(not hint[b][f] and any(not hint[a][f] for a in range(b))
                    for f in range(e+1,n))
        inner = any(not hint[c][e] and any(not hint[c][d] for d in range(c+1,e))
                    for c in range(b+1,e-1))
        o, z = O[b,e], I[b,e] = var(outer), var(inner)
        F.append([E[b,e+1], -P[b,e+1], o])
        if (b,e+1) in O:
            F.append([-O[b,e+1], o])
        F.append([E[b+1,e], -Q[b+1,e], z])
        if (b+1,e) in I:
            F.append([-I[b+1,e], z])
        F.append([E[b,e], -o, -z])

def line(c):
    return (" ".join(map(str, [*c, 0])) + "\n").encode("ascii")

cnf = (f"p cnf {len(phase)} {len(F)}\n".encode() + b"".join(map(line,F)))
print("Unrestricted CNF: edge variables, total variables, clauses, SHA256:",
      len(E), len(phase), len(F), sha256(cnf).hexdigest(), flush=True)

with Glucose4(bootstrap_with=F, with_proof=True) as s:
    s.set_phases(phase)  # No assumptions, unit clauses, or fixed witness edges.
    timer = Timer(165, s.interrupt)
    timer.start()
    try:
        result = s.solve_limited(expect_interrupt=True)
    finally:
        timer.cancel()
    print("Solver:", result, s.accum_stats(), "elapsed", round(monotonic()-start,1), flush=True)
    if result is True:
        model = set(s.get_model())
        answer = "".join("1" if E[p] in model else "0" for p in pairs)
        observed = counts(matrix(n, answer))
        print("N=23 bits:", answer, "\nCounts:", observed,
              "denominators:", comb(n,5), comb(n,6), flush=True)
        assert observed == (0,0)
    elif result is False:
        out = Path(mkdtemp(prefix="mc5-ap6-", dir="."))
        (out/"instance.cnf").write_bytes(cnf)
        s.prfile.seek(0)
        with (out/"proof.drup").open("wb") as target:
            copyfileobj(s.prfile, target)
        print("Certificate:", out, "proof bytes:", (out/"proof.drup").stat().st_size, flush=True)

        # Independent checker: only unit propagation, never solve(). Retaining
        # deleted clauses is sound because every retained addition is proved.
        digest, checked, empty = sha256(), 0, False
        with Minisat22(bootstrap_with=F) as checker, (out/"proof.drup").open("rb") as proof:
            for raw in proof:
                raw = raw.strip()
                if not raw or raw.startswith(b"d"):
                    continue
                nums = list(map(int, raw.split()))
                assert nums[-1] == 0 and 0 not in nums[:-1]
                clause = nums[:-1]
                consistent, _ = checker.propagate(assumptions=[-x for x in clause])
                if consistent:
                    print("Not verified: non-RUP addition", checked+1, clause, flush=True)
                    break
                checked += 1
                digest.update(line(clause))
                if not clause:
                    empty = True
                    break
                if not checker.add_clause(clause, no_return=False):
                    digest.update(line([]))
                    empty = True
                    break
                if checked % 2000 == 0 and monotonic()-start > 275:
                    break
        print("RUP additions checked:", checked, "derived empty:", empty,
              "checked-prefix SHA256:", digest.hexdigest(), flush=True)
```
