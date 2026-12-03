```python
from itertools import combinations, permutations, product, chain
from threading import Timer
from time import monotonic
from hashlib import sha256
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Glucose4, Minisat22

# Check whether the transversal-path constraints alone suffice, without
# the control-cycle blocking clause or the within-class lex constraints.
# Independently verify the UNSAT proof by reverse unit propagation (RUP).
start = monotonic()
V = [tuple(range(4*i, 4*i+4)) for i in range(5)]
E = [(u, v) for u, v in combinations(range(20), 2) if u//4 != v//4]
arc = {}
for h, (u, v) in enumerate(E, 1):
    arc[u, v], arc[v, u] = h, -h
assert len(E) == 160

def translate(q, t):
    p = tuple((x+t) % 5 for x in q)
    k = p.index(0)
    return p[k:] + p[:k]

orders = sorted({min(translate((0,)+p, t) for t in range(5))
                 for p in permutations(range(1, 5))})
assert len(orders) == 8

digits = list(product(range(4), repeat=4))
disjoint = [[j for j, u in enumerate(digits) if all(x != y for x, y in zip(t, u))]
            for t in digits]
assert all(len(row) == 81 for row in disjoint)

def formula():
    pool = IDPool(start_from=161)
    for u in range(20):
        row = [arc[u, v] for v in range(20) if v//4 != u//4]
        yield from CardEnc.equals(row, 8, vpool=pool, encoding=EncType.seqcounter).clauses

    # At least 4^5 - 2*20*2^4 = 384 transversals have no source/sink,
    # hence have a directed 5-cycle. The 256 simultaneous-translation
    # orbits each consist of four disjoint transversals, so fix two.
    for i in range(5):
        yield [arc[4*i, 4*((i+1) % 5)]]
    sels = [pool.id() for _ in orders]
    yield sels
    for s, q in zip(sels, orders):
        for i, j in zip(q, q[1:]+q[:1]):
            yield [-s, arc[4*i+1, 4*j+1]]

    for i, C in enumerate(V):
        Ts = list(product(*(V[j] for j in range(5) if j != i)))
        for a, b in combinations(C, 2):
            f = [pool.id() for _ in Ts]
            g = [pool.id() for _ in Ts]
            for (x, y), flags in (((a, b), f), ((b, a), g)):
                for T, flag in zip(Ts, flags):
                    for p in permutations(T):
                        walk = (x,) + p + (y,)
                        yield [flag] + [-arc[u, v] for u, v in zip(walk, walk[1:])]
            for h, row in enumerate(disjoint):
                for j in row:
                    yield [-f[h], -g[j]]

with Glucose4(with_proof=True) as S:
    nclauses = 0
    for clause in formula():
        S.add_clause(clause)
        nclauses += 1
    print("input clauses", nclauses, "variables", S.nof_vars(), flush=True)
    timer = Timer(max(0.1, 150-(monotonic()-start)), S.interrupt)
    timer.start()
    try:
        status = S.solve_limited(expect_interrupt=True)
    finally:
        timer.cancel()
        timer.join()
    print("path-only SAT status", status, "stats", S.accum_stats(),
          "elapsed", round(monotonic()-start, 2), flush=True)
    if status is True:
        true = set(S.get_model())
        print("survivor bits", ''.join(str(int(i in true)) for i in range(1, 161)), flush=True)
    proof = S.get_proof() if status is False else None

if proof is not None:
    digest = sha256()
    for line in proof:
        digest.update((line + '\n').encode('ascii'))
    print("proof lines", len(proof), "SHA256", digest.hexdigest(), flush=True)

    # No search calls on this second solver. Keep deleted clauses: a
    # contradiction by unit propagation remains one in a stronger database.
    with Minisat22() as R:
        for clause in formula():
            R.add_clause(clause)
        checked = 0
        for line in chain(proof, ("0",)):
            if line.startswith("d"):
                continue
            C = list(map(int, line.split()))
            assert C.pop() == 0
            consistent, _ = R.propagate(assumptions=[-e for e in C])
            if consistent:
                raise AssertionError(("non-RUP addition", checked+1, C))
            checked += 1
            if not R.add_clause(C, no_return=False):
                print("RUP VERIFIED: root contradiction after", checked,
                      "checked additions; elapsed", round(monotonic()-start, 2), flush=True)
                break
        else:
            raise AssertionError("proof did not reach a contradiction")
```
