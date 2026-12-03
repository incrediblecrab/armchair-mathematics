```python
from itertools import combinations, combinations_with_replacement, pairwise
from hashlib import sha256
from threading import Timer
from time import monotonic
from pysat.solvers import Glucose4, Minisat22

V = range(1, 14)
edges = list(combinations(V, 2))
edge_id = {p: i for i, p in enumerate(edges, 1)}
def doubled(v):
    return 78 + v

q = int("2e471ebd2ff7f7f0bf8", 16)
M = {2, 3, 5, 6, 7, 8, 11, 12}
def direct(M):
    blocks = [v for v in V for _ in range(1 + (v in M))]
    red = {(i, j) for i, j in combinations(range(1, len(blocks)+1), 2)
           if blocks[i-1] != blocks[j-1]
           and (q >> (edge_id[blocks[i-1], blocks[j-1]] - 1)) & 1}
    def copies(n, order, colour):
        result = []
        for t in combinations(range(1, len(blocks)+1), n):
            walk = [t[j-1] for j in order]
            if all((tuple(sorted(p)) in red) == colour for p in pairwise(walk)):
                result.append(t)
        return result
    return (blocks, copies(4, (1,2,3,4,1), True),
            copies(7, (1,7,2,6,3,5,4), False))

blocks, r, b = direct(M)
assert len(r) == 0 and len(b) == 1
t = b[0]
projection = tuple(blocks[i-1] for i in t)
print("21 vertices: unique blue AP7 (in increasing order)", t,
      "quotient ranks", projection)
v = next(v for v in projection if projection.count(v) == 2)
blocks20, r20, b20 = direct(M - {v})
assert (len(r20), len(b20)) == (0, 0)
print("20 vertices: doubled ranks", sorted(M - {v}), "direct counts",
      (len(r20), len(b20)), flush=True)

# Independent joint SAT test: no quotient or doubling mask is fixed.
cnf = []
for a,b,c,d in combinations(V,4):
    cnf.append([-edge_id[p] for p in ((a,b),(b,c),(c,d),(a,d))])
for a,b,c,d,e in combinations(V,5):
    cnf.append([edge_id[p] for p in ((a,e),(b,e),(b,d),(c,d))])
# Every six ranks contain a doubled rank, i.e. at least eight are doubled.
cnf.extend([doubled(v) for v in s] for s in combinations(V,6))

lift = set()
placements = 0
for t in combinations_with_replacement(V,7):
    if any(t[i] == t[i+2] for i in range(5)):
        continue
    placements += 1
    walk = [t[i] for i in (0,6,1,5,2,4,3)]
    clause = {-doubled(a) for a,b in pairwise(t) if a == b}
    clause.update(edge_id[tuple(sorted((a,b)))] for a,b in pairwise(walk) if a != b)
    lift.add(tuple(sorted(clause)))
cnf.extend(sorted(lift))
assert placements == 27742
print("Joint CNF: variables 91; placements", placements, "distinct lifted clauses",
      len(lift), "total clauses", len(cnf), flush=True)

start = monotonic()
with Glucose4(bootstrap_with=cnf, with_proof=True) as prover:
    timer = Timer(155, prover.interrupt)
    timer.start()
    try:
        sat = prover.solve_limited(expect_interrupt=True)
    finally:
        timer.cancel()
    proof = prover.get_proof() if sat is False else None
print("Joint SAT result:", {False: "UNSAT", True: "SAT", None: "timeout"}[sat],
      "seconds", round(monotonic()-start, 2), flush=True)
if proof is not None:
    print("Proof lines", len(proof), "SHA256 (LF after every line)",
          sha256(("\n".join(proof)+"\n").encode()).hexdigest(), flush=True)
    # Ignore deletions: each RUP addition remains valid with extra premises.
    added = 0
    verified = False
    with Minisat22(bootstrap_with=cnf) as checker:
        for line in proof:
            if line.startswith("d "):
                continue
            if monotonic()-start > 265:
                print("Independent proof check timed out at addition", added+1)
                break
            c = list(map(int, line.split()))
            assert c.pop() == 0
            ok, _ = checker.propagate(assumptions=[-x for x in c])
            if ok:
                print("Not RUP at addition", added+1)
                break
            added += 1
            if not c:
                verified = True
                break
            checker.add_clause(c)
    print("Independently verified empty clause:", verified, "RUP additions:", added)
```
