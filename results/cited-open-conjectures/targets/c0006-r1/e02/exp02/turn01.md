```python
from itertools import combinations, product
from math import comb
from pysat.card import CardEnc, EncType
from pysat.solvers import Glucose4, Minisat22

def check_refutation(cnf, proof):
    # Replay additions by reverse unit propagation. Keeping deleted clauses
    # is sound: every clause in the checker is already implied by the input.
    with Minisat22() as v:
        for c in cnf:
            if not v.add_clause(c, no_return=False):
                return "checked: input unit conflict", 0
        n = 0
        for line in proof or ():
            words = line.split()
            if not words or words[0] == "d":
                continue
            assert words[-1] == "0"
            c = list(map(int, words[:-1]))
            if v.propagate(assumptions=[-x for x in c])[0]:
                return "not checked: non-RUP addition", n
            n += 1
            if not c or not v.add_clause(c, no_return=False):
                return "checked: derived contradiction", n
        if not v.propagate()[0]:
            return "checked: final unit conflict", n
        return "not checked: proof ended without contradiction", n

def experiment(slope):
    cells = sorted(product(range(1, 8), range(1, 5)),
                   key=lambda p: (slope*p[0] + p[1], p[0]))
    V = range(28)
    h = [p[0] for p in cells]
    hole = [i+1 for i in V]
    card = CardEnc.atmost(lits=hole, bound=2, encoding=EncType.seqcounter)
    cnf = list(card.clauses)
    cnf.extend([x for x in hole if x != y] for y in hole)  # at least two
    top = card.nv

    # 0 = forced blue, -1 = forced red, positive = red iff variable true.
    edge = {}
    for i, j in combinations(V, 2):
        if h[i] >= h[j]:
            edge[i,j] = 0
        elif h[j] == h[i]+1 or (h[i],h[j]) == (1,7):
            top += 1
            edge[i,j] = top
        else:
            edge[i,j] = -1

    # Reachability through retained consecutive heights, from each source s.
    nr = 0
    for s in V:
        if h[s] != 1:
            continue
        reach = {}
        for j in range(s+1, 28):
            if h[j] == 1:
                continue
            top += 1
            reach[j] = top
            if h[j] == 2:
                cnf.append([hole[s], hole[j], -edge[s,j], reach[j]])
                nr += 1
            else:
                for i in range(s+1, j):
                    if h[i] == h[j]-1:
                        cnf.append([-reach[i], hole[j], -edge[i,j], reach[j]])
                        nr += 1
            if h[j] == 7:
                cnf.append([-reach[j], -edge[s,j]])
                nr += 1

    nb = 0
    forced = []
    for a,b,c,d,e in combinations(V, 5):
        colors = (edge[a,e], edge[b,e], edge[b,d], edge[c,d])
        if -1 in colors:
            continue
        Q = (a,b,c,d,e)
        cnf.append([hole[i] for i in Q] + [x for x in colors if x])
        nb += 1
        if not any(colors):
            forced.append(sum(1 << i for i in Q))
    surviving = sum(all(mask & ((1 << i) | (1 << j)) for mask in forced)
                    for i,j in combinations(V, 2))
    print("slope", slope, "variables", top, "clauses", len(cnf),
          "red_reach_clauses", nr, "blue_tuple_clauses", nb,
          "forced_blue_tuples", len(forced),
          "hole_pairs_hitting_all_forced_tuples", surviving, "/ 378", flush=True)

    with Glucose4(bootstrap_with=cnf, with_proof=True) as solver:
        solver.conf_budget(80000)
        ans = solver.solve_limited()
        print("SAT result", ans, "conflicts", solver.accum_stats()["conflicts"], flush=True)
        if ans is False:
            print("refutation", check_refutation(cnf, solver.get_proof()), flush=True)
            return
        if ans is None:
            return
        positive = {x for x in solver.get_model() if x > 0}

    kept = [v for v in V if hole[v] not in positive]
    assert len(kept) == 26
    red = [[False]*26 for _ in kept]
    for i,j in combinations(range(26), 2):
        x = edge[kept[i],kept[j]]
        red[i][j] = (x == -1 or x in positive)
    heights = []
    for j in range(26):
        heights.append(1 + max((heights[i] for i in range(j) if red[i][j]), default=0))
    cycles = sum(red[a][g] and red[a][b] and red[b][c] and red[c][d]
                 and red[d][e] and red[e][f] and red[f][g]
                 for a,b,c,d,e,f,g in combinations(range(26), 7))
    paths = sum(not (red[a][e] or red[b][e] or red[b][d] or red[c][d])
                for a,b,c,d,e in combinations(range(26), 5))
    print("holes", [cells[i] for i in V if i not in kept],
          "actual_max_height", max(heights), "red_MC7", cycles, "/", comb(26,7),
          "blue_AP5", paths, "/", comb(26,5))
    print("lexicographic_edge_bits_1_red",
          "".join(str(int(red[i][j])) for i,j in combinations(range(26), 2)), flush=True)
    assert (max(heights), cycles, paths) == (7, 0, 0)

for slope in (1, 2, 4):
    experiment(slope)
```
