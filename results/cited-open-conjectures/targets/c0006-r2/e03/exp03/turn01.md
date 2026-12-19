```python
from itertools import combinations
from threading import Timer
from pysat.card import CardEnc
from pysat.formula import IDPool
from pysat.solvers import Solver

N = 28
V = range(N)
C = range(5)
pairs = list(combinations(V, 2))
triples = list(combinations(V, 3))

def unit_conflict(clauses, assumption):
    true = {assumption}
    while True:
        before = len(true)
        for clause in clauses:
            if any(lit in true for lit in clause):
                continue
            remaining = [lit for lit in clause if -lit not in true]
            if not remaining:
                return True
            if len(remaining) == 1:
                true.add(remaining[0])
        if len(true) == before:
            return False

def run(name, degrees):
    pool = IDPool()
    var = pool.id
    false = var()
    red = [[false] * N for _ in V]
    for i, j in pairs:
        red[i][j] = red[j][i] = var()

    # These are graph names, NOT ordered positions. A free permutation below
    # determines the ordered positions of every vertex, including exceptions.
    # After removing low-degree vertices, a shortest odd cycle has length g
    # with g*delta <= 2|H|. All its vertices have original degree 11.
    low = sum(d < 11 for d in degrees)
    assert N - low > 2 * 11
    girths = [g for g in range(5, N - low + 1, 2)
              if g * (11 - low) <= 2 * (N - low)]
    assert girths == [5]

    core = [[-false]]
    for i, j, k in triples:
        core.append([-red[i][j], -red[i][k], -red[j][k]])
    for i, j in combinations(C, 2):
        core.append([red[i][j] if j - i in (1, 4) else -red[i][j]])

    # The pentagon receives 55 incidences. Each vertex contributes at most
    # two, so precisely one vertex z contributes one. Rotate its neighbour to 0.
    z, x, y = 5, 6, 7
    assert 2 * N - 5 * 11 == 1
    for i in C:
        core.append([red[z][i] if i == 0 else -red[z][i]])
    for v in V:
        if v != z:
            for omit in C:
                core.append([red[v][i] for i in C if i != omit])

    # N(2) is an independent 11-set not containing z, so z must see a
    # member x of it; likewise y for N(3). Otherwise there is a blue K12.
    # x,y are outside C and distinct, since 2 and 3 are adjacent.
    for a, b in ((z, x), (x, 2), (z, y), (y, 3)):
        core.append([red[a][b]])

    # N(z) is disjoint from both N(x) and N(y). Hence x,y have at least
    # d(x)+d(y)+d(z)-28 common neighbours, including z. Name a second one
    # by a disjunction, trying even the pentagon vertices as candidates.
    lower = sum(sorted(degrees)[:3]) - N
    assert lower > 1
    choices = []
    for w in V:
        if w not in (x, y, z):
            s = var()
            choices.append(s)
            core.extend(([-s, red[x][w]], [-s, red[y][w]]))
    core.append(choices)

    # Independently check a failed-literal certificate against the core:
    # each negative unit must follow by unit propagation under its negation.
    failed = [s for s in choices if unit_conflict(core, s)]
    assert len(failed) == len(choices)
    cnf = core.copy()

    def onehot(lits):
        cnf.append(lits)
        cnf.extend([-a, -b] for a, b in combinations(lits, 2))

    def conditional_equal(s, a, b):
        cnf.extend(([-s, -a, b], [-s, a, -b]))

    def exactly(lits, k):
        cnf.extend(CardEnc.equals(lits=lits, bound=k, vpool=pool).clauses)

    perm = [[var() for a in V] for i in V]
    for i in V:
        onehot(perm[i])
        onehot([perm[j][i] for j in V])
    row = [[var() for j in V] for a in V]
    for j in V:
        for b in V:
            for a in V:
                conditional_equal(perm[j][b], row[a][j], red[a][b])
    edge = {}
    for i, j in pairs:
        edge[i, j] = var()
        for a in V:
            conditional_equal(perm[i][a], edge[i, j], row[a][j])

    exceptional = [var() for i in V] if low else []
    if low:
        exactly(exceptional, low)
    for i in V:
        lits = [edge[min(i, j), max(i, j)] for j in V if j != i]
        if low:
            lits.append(exceptional[i])
            if 9 in degrees:
                extra = var()
                cnf.extend(([-extra, exceptional[i]], [extra, -exceptional[i]]))
                lits.append(extra)
        exactly(lits, 11)

    # A DP state means an inward chain reaches this edge. Odd moves advance
    # the left endpoint; even moves retreat the right endpoint. A tenth move
    # is forbidden. Forward implications suffice: reachable states are forced,
    # and setting precisely the reachable states true satisfies the encoding.
    previous = {ij: -e for ij, e in edge.items()}
    for move in range(1, 11):
        current = {}
        for a, b, c in triples:
            outer = (a, c)
            if outer not in previous:
                continue
            inner = (b, c) if move % 2 else (a, b)
            clause = [-previous[outer], edge[inner]]
            if move < 10:
                if inner not in current:
                    current[inner] = var()
                clause.append(current[inner])
            cnf.append(clause)
        previous = current

    # These units have just been independently checked; the disjunction of
    # all choices is in the original core, completing the refutation.
    cnf.extend([-s] for s in failed)
    with Solver(name="g4", bootstrap_with=cnf) as solver:
        timer = Timer(295, solver.interrupt)
        timer.start()
        try:
            result = solver.solve_limited(expect_interrupt=True)
        finally:
            timer.cancel()
        print(name, "red_edges", sum(degrees) // 2, "possible_girths", girths,
              "common_neighbours_required", lower,
              "second_witness_branches_refuted", len(failed),
              "of", len(choices), "SAT_result", result, flush=True)
        assert result is False

blue_bound = sum(range(18, 28))
print("blue_edge_bound", blue_bound, "red_edge_minimum", len(pairs) - blue_bound)
types = [set(t) for t in combinations(C, 2) if t[1] - t[0] not in (1, 4)]
xt = [t for t in types if 2 in t and 0 not in t]
yt = [t for t in types if 3 in t and 0 not in t]
print("possible_C_traces_of_x_and_y", xt, yt,
      "possible_C_traces_of_second_common_neighbour",
      [t for u in xt for v in yt for t in types if t.isdisjoint(u | v)])
run("all_11", [11] * 28)
run("one_9", [9] + [11] * 27)
run("two_10", [10, 10] + [11] * 26)
```
