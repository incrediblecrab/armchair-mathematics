```python
from itertools import combinations
from collections import Counter

# Look for a single obstruction covering whole families of completions.
# Q_C denotes the nonterminal, outdegree-four vertices in block C.
# Every arc entering Q_C from outside Q_C is either a terminal arc or
# the single light arc of C. Delete the HEADS of all these entry arcs.
V = set(range(18))
I = set(range(10))
parent = (0, 0, 1, 2, 3, 5, 5, 6, 7, 8)
stages, template_cuts, grade_cuts = Counter(), Counter(), Counter()
cert_examples = {}

for term in combinations((1, 2, 3, 4, 6, 7, 8, 9), 2):
    T = set(term)
    O = sorted(I - T)
    p = {i: i if i in T else 10 + O.index(i) for i in I}
    H = {(u, v) for i, j in enumerate(parent) for u, v in ((i, p[j]), (j, p[i]))}
    need = {u: 4 - sum(i == u for i, j in H) for u in I}
    heavy_dest = {v for u, v in H if u in T and v not in T}
    # The first terminal along a path has a nonterminal parent.
    assert heavy_dest and heavy_dest.isdisjoint(O)
    free = sorted(set(O) - {0, 5})
    for m in range(64):
        QA = {0} | {u for i, u in enumerate(free) if m >> i & 1}
        QB = set(O) - QA
        A = QA | {p[i] for i in QB}
        B = QB | {p[i] for i in QA}
        if any((u, v) not in ((0, p[0]), (5, p[5])) and
               ((u in A and v in B) or (u in B and v in A)) for u, v in H):
            continue
        stages["double-root roles"] += 1
        # Both roots need two distinct nonheavy neighbors in their own Q_C.
        if min(len(QA), len(QB)) < 3:
            stages["too few Q in one block for root degree"] += 1
            continue
        # In a block with a heavy terminal destination, at most ONE
        # Q vertex can be a terminal destination: the total bound is two.
        badblock = A if heavy_dest & A else B
        U = QA if badblock == A else QB
        assert heavy_dest & badblock and len(U) >= 3
        stages["role excluded by symbolic entry-head bound"] += 1

        # Independently certify the bound on maximal graphs. Relax EVERY
        # internal Q->Q matrix to complete and add its reversed partner.
        # Thus a failing deletion covers every degree-feasible subgraph.
        dense = {(i, j) for group in (QA, QB) for i in group for j in group if i != j}
        base = H | dense | {(p[j], p[i]) for i, j in dense}
        for js in combinations(O, need[term[0]]):
            for jt in combinations(O, need[term[1]]):
                N = {(term[0], j) for j in js} | {(term[1], j) for j in jt}
                dest = heavy_dest | set(js) | set(jt)
                if max(len(dest & A), len(dest & B)) > 2:
                    continue
                pre = base | N | {(p[j], p[i]) for i, j in N}
                for a in sorted(QA):
                    for b in sorted(QB):
                        E = pre | {(p[a], b), (p[b], a)}
                        S = {v for u, v in E if v in U and u not in U}
                        Y = U - S
                        X = V - U
                        assert X and Y and len(S) <= 2
                        assert not any(u in X and v in Y for u, v in E)
                        template_cuts[len(S)] += 1
                        cert_examples.setdefault(len(S), (term, sorted(QA), js, jt, (a, b),
                                                          sorted(X), sorted(S), sorted(Y)))

                        # Count exact-degree completions covered by this
                        # certificate without enumerating directed graphs.
                        def count_matrices(group):
                            from functools import lru_cache
                            vs = sorted(group)
                            d = tuple(3 - int(j in (a, b)) - int(j in js) - int(j in jt)
                                      for j in vs)
                            @lru_cache(None)
                            def rec(k, d):
                                if k == len(vs):
                                    return int(not any(d))
                                opts = [j for j in range(len(vs)) if j != k and d[j] > 0]
                                return sum(rec(k+1, tuple(x - int(j in cols)
                                                          for j, x in enumerate(d)))
                                           for cols in combinations(opts, need[vs[k]]))
                            return rec(0, d)
                        grade_cuts[len(S)] += count_matrices(QA) * count_matrices(QB)

print("role coverage:", dict(stages))
print("maximal templates by size of explicit failing deletion:", sorted(template_cuts.items()))
print("exact-degree completions covered by deletion size:", sorted(grade_cuts.items()))
print("example per size (term, QA, terminal Q rows, light indices, X, S, Y):", cert_examples)
assert sum(grade_cuts.values()) == 5248
```
