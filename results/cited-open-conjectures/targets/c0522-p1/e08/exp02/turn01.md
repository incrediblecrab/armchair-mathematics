```python
from itertools import combinations
from pysat.card import CardEnc
from pysat.formula import IDPool
from pysat.solvers import Solver

B = range(15)
A = range(8)
bit = [1 << b for b in B]
FULL = (1 << 15) - 1
masks = {k: [sum(bit[b] for b in t) for t in combinations(B, k)] for k in (7, 8)}
partner = {0: 1, 1: 0, 2: 3, 3: 2}

def test(name, core):
    low = sum(bit[b] for b in B if core[b].bit_count() == 4)
    assert low.bit_count() == 5 and sum(map(int.bit_count, core)) == 70
    bb = [(b, c, (core[b] & core[c]).bit_count())
          for b, c in combinations(B, 2) if not core[b] & bit[c]]
    # Two nonadjacent columns with no common core neighbor must have
    # identical four-element A-neighborhoods.
    equalities = [bit[b] | bit[c] for b, c, d in bb if d == 0]
    def respects_equalities(p):
        return all((p & z) in (0, z) for z in equalities)

    single, paired = [], []
    for k in (7, 8):
        for p in masks[k]:
            deficits = 0
            for b in B:
                if p & bit[b]:
                    continue
                d = (p & core[b]).bit_count()
                if d < (4 if k == 8 else 3):
                    break
                if d == 3:
                    deficits |= bit[b]
            else:
                if k == 8:
                    single.append(p)
                else:
                    paired.append((p, deficits))

    iso = [p for p in single if respects_equalities(p)]
    eligible = {p for p, _ in paired if respects_equalities(p)}
    pairs = []
    raw_pairs = 0
    for j, (p, needp) in enumerate(paired):
        for q, needq in paired[j:]:
            if needp & ~q or needq & ~p:
                continue
            raw_pairs += 1
            # A size-seven row has 7*3 intersections with other rows,
            # counted with multiplicity. Six nonpartners each need >=3.
            if p in eligible and q in eligible and (p & q).bit_count() <= 3:
                pairs.append((p, q))

    prefix = (name, len(single), len(paired), raw_pairs, len(equalities),
              len(iso), len(pairs))
    if not iso or not pairs:
        print(*prefix, "empty-table assignments=0", flush=True)
        return
    si = [(p & low).bit_count() for p in iso]
    pi = [(p & low).bit_count() + (q & low).bit_count() for p, q in pairs]
    lo, hi = 4*min(si) + 2*min(pi), 4*max(si) + 2*max(pi)
    if not lo <= 20 <= hi:
        print(*prefix, f"low-column-range=[{lo},{hi}] excludes 20; assignments=0", flush=True)
        return

    pool, cnf = IDPool(), []
    x = [[pool.id() for b in B] for a in A]

    def at_least(lits, k):
        if k > 0:
            cnf.extend(CardEnc.atleast(lits, bound=k, vpool=pool).clauses)

    def common(u, v):
        z = pool.id()
        cnf.extend(([-z, u], [-z, v], [z, -u, -v]))
        return z

    endpoints = sorted({p for pair in pairs for p in pair})
    for a in A:
        selectors = []
        for p in (endpoints if a in partner else iso):
            s = pool.id()
            selectors.append(s)
            for b in B:
                cnf.append([-s, x[a][b] if p & bit[b] else -x[a][b]])
        cnf.append(selectors)
        if a in partner:
            for b in B:
                contributors = [x[a][c] for c in B if core[b] & bit[c]]
                contributors.append(x[partner[a]][b])
                for clause in combinations(contributors, len(contributors) - 3):
                    cnf.append([x[a][b], *clause])

    for b in B:
        cnf.extend(CardEnc.equals([x[a][b] for a in A], bound=4, vpool=pool).clauses)
    for a, h in combinations(A, 2):
        if partner.get(a) != h:
            at_least([common(x[a][b], x[h][b]) for b in B], 3)
    for b, c, d in bb:
        if d == 0:
            for a in A:
                cnf.extend(([-x[a][b], x[a][c]], [x[a][b], -x[a][c]]))
        elif d < 4:
            at_least([common(x[a][b], x[a][c]) for a in A], 4-d)

    # Count projected incidence assignments, never auxiliary SAT models.
    # No core or row symmetry is imposed. Stop the pilot at five per core.
    count, first = 0, None
    with Solver(name="g4", bootstrap_with=cnf) as solver:
        while count < 5 and solver.solve():
            model = set(solver.get_model())
            rows = [sum(bit[b] for b in B if x[a][b] in model) for a in A]
            # Independently reconstruct H: root 0, A=1..8, B=9..23.
            H = [0]*24
            def join(u, v):
                H[u] |= 1 << v
                H[v] |= 1 << u
            for a, p in enumerate(rows):
                join(0, 1+a)
                for b in B:
                    if p & bit[b]:
                        join(1+a, 9+b)
            join(1, 2)
            join(3, 4)
            for b, c in combinations(B, 2):
                if core[b] & bit[c]:
                    join(9+b, 9+c)
            assert max(map(int.bit_count, H)) == 9
            assert min((H[u] & H[v]).bit_count() for u, v in combinations(range(24), 2)
                       if not H[u] & (1 << v)) == 4
            if first is None:
                first = [hex(p) for p in rows]
            count += 1
            solver.add_clause([-z if z in model else z for row in x for z in row])
    print(*prefix, f"assignments={'at least ' if count == 5 else ''}{count}",
          "first=" + str(first), flush=True)

print("core raw_single_masks raw_paired_masks raw_unordered_pairs equal_column_pairs "
      "filtered_single_masks filtered_unordered_pairs result", flush=True)
for i, j in combinations(range(1, 8), 2):
    steps = {8, i, 16-i, j, 16-j}
    test(f"C({i},{j})",
         [sum(bit[c] for c in B if (c-b) % 16 in steps) for b in B])
test("folded5", [sum(bit[c] for c in B if ((b+1) ^ (c+1)) in {1, 2, 4, 8, 15})
                 for b in B])
```
