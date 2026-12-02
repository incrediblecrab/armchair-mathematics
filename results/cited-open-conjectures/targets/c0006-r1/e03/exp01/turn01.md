```python
from itertools import combinations
from math import comb
from threading import Timer
from time import monotonic
from hashlib import sha256
from pysat.solvers import Glucose4, Minisat22

def count_copies(n, red):
    cycles = paths = 0
    for v in combinations(range(n), 8):
        if (v[0], v[-1]) in red and all(e in red for e in zip(v, v[1:])):
            cycles += 1
    for a, b, c, d in combinations(range(n), 4):
        if (a, d) not in red and (b, d) not in red and (b, c) not in red:
            paths += 1
    return cycles, comb(n, 8), paths, comb(n, 4)

triples = [tuple(range(s, s + 3)) for s in range(2, 20, 3)]
blue22 = {(0, 1), (20, 21), (0, 2), (0, 3), (0, 20),
          (1, 20), (1, 21), (19, 21)}
for t in triples:
    blue22.update(combinations(t, 2))
for t, u in zip(triples, triples[1:]):
    blue22.update((t[-1], x) for x in u[:2])
red22 = set(combinations(range(22), 2)) - blue22
lower = count_copies(22, red22)
print("N=22: red copies/tuples, blue copies/tuples:", lower, flush=True)
assert lower[0] == lower[2] == 0

n = 23
edges = list(combinations(range(n), 2))
E = {e: x for x, e in enumerate(edges, 1)}
nv = len(E)
cnf = []

# All four-vertex obstructions, with traversal a,d,b,c.
for a, b, c, d in combinations(range(n), 4):
    cnf.append([E[a,d], E[b,d], E[b,c]])
nblue = len(cnf)

# Insert one vertex in the lower witness for phase preferences ONLY.
def lift(i):
    return i + (i >= 11)
seed = {(lift(i), lift(j)) for i, j in red22}
seed.update((i, 11) for i in range(9))
seed.update((11, j) for j in range(14, n))
phase = [x if e in seed else -x for e, x in E.items()]

P = {(2, i, j): x for (i, j), x in E.items()}
reachable = {x for e, x in E.items() if e in seed}
for t in range(3, 9):
    for i in range(n - 7):
        # Omitted states cannot be prefixes of an increasing 8-tuple.
        for j in range(i + t - 1, n - (8 - t)):
            nv += 1
            P[t,i,j] = nv
            reached = False
            for h in range(i + t - 2, j):
                p, r = P[t-1,i,h], E[h,j]
                cnf.append([-p, -r, nv])
                reached |= p in reachable and r in reachable
            if reached:
                reachable.add(nv)
            phase.append(nv if reached else -nv)
            if t == 8:
                cnf.append([-nv, -E[i,j]])

# Forward implications suffice: every actual path forces its flag,
# and setting just the actual path flags extends any avoiding colouring.
print("N=23: free edges, variables, blue clauses, total clauses:",
      len(E), nv, nblue, len(cnf), flush=True)
start = monotonic()
with Glucose4(bootstrap_with=cnf, with_proof=True) as s:
    s.set_phases(phase)
    timer = Timer(175, s.interrupt)
    timer.daemon = True
    timer.start()
    try:
        result = s.solve_limited(expect_interrupt=True)
    finally:
        timer.cancel()
    print("solver:", result, "seconds:", round(monotonic()-start, 2),
          "stats:", s.accum_stats(), flush=True)
    if result is True:
        model = set(s.get_model())
        bits = ''.join('1' if E[e] in model else '0' for e in edges)
        assert len(bits) == 253
        copies = count_copies(n, {e for e, bit in zip(edges, bits) if bit == '1'})
        print("lexicographic bits (1=red):", bits)
        print("red copies/tuples, blue copies/tuples:", copies)
        assert copies[0] == copies[2] == 0
    elif result is False:
        proof = s.get_proof()
        print("proof lines:", len(proof), flush=True)

if result is False:
    # Independent reverse-unit-propagation check, starting from the
    # unrestricted CNF with no phases or assumptions. Keeping deleted
    # clauses is sound because each retained addition was already verified.
    additions = 0
    empty = False
    digest = sha256()
    with Minisat22(bootstrap_with=cnf) as check:
        for index, line in enumerate(proof):
            digest.update((line + '\n').encode())
            words = line.split()
            if not words or words[0] == 'd':
                continue
            assert words[-1] == '0'
            clause = list(map(int, words[:-1]))
            consistent, _ = check.propagate(assumptions=[-x for x in clause])
            if consistent:
                print("UNVERIFIED: non-RUP addition at line", index + 1,
                      "after", additions, "verified additions", flush=True)
                break
            additions += 1
            if not clause:
                empty = True
                break
            check.add_clause(clause)
    print("checked additions:", additions, "derived empty clause:", empty,
          "processed proof SHA256:", digest.hexdigest(), flush=True)
elif result is None:
    print("TIMEOUT: no conclusion on the unrestricted instance.", flush=True)
```
