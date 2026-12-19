```python
from itertools import combinations, product
from pysat.solvers import Glucose4

# Seek a finite coloring table for arbitrary cycle lengths, not merely 3 and 5.
# Types 0..9 are the internal edges in the order below. Types 10..13 are
# R1_(i-1)--v_i, v_i--L1_i, R2_(i-1)--L2_i, v_i--pendant_i.
B = [(0,1),(1,2),(2,3),(5,7),(4,7),(4,6),(0,4),(1,5),(2,6),(3,7)]
def patch(k, cyclic=False):
    E, labels = [], []
    for i in range(k):
        h = (i-1)%k if cyclic else i-1
        edges = [((i,a),(i,b)) for a,b in B]
        edges += [((h,5),(i,8)), ((i,8),(i,0)), ((h,6),(i,3)), ((i,8),(i,9))]
        for t,(a,b) in enumerate(edges):
            E.append(frozenset((a,b)))
            labels.append((i,t))
    assert len(set(E)) == len(E)
    return E, labels

# Every step in the line graph changes the tile index by at most one.
# Thus every forbidden pair together with its intervening edge, if any,
# lifts to an open patch of at most three consecutive edge tiles.
E, labels = patch(3)
adj = [{j for j,f in enumerate(E) if j != i and e & f} for i,e in enumerate(E)]
conflicts = []
for i,A in enumerate(adj):
    for j in A.union(*(adj[a] for a in A)):
        if j > i:
            conflicts.append((labels[i], labels[j], 0 if j in A else 2))

def check(E, C):
    for c in range(6):
        F = [e for e,d in zip(E,C) if c == d]
        U = set().union(*F)
        assert len(U) == 2*len(F)
        if c >= 2:
            assert {e for e in E if e <= U} == set(F)

for offsets in [(0,), (-1,0), (0,1), (-1,0,1)]:
    patterns = list(product((0,1), repeat=len(offsets)))
    def var(p,t,c):
        return 1 + (patterns.index(p)*14+t)*6+c
    clauses = set()
    for p in patterns:
        for t in range(14):
            row = tuple(var(p,t,c) for c in range(6))
            clauses.add(row)
            clauses.update((-a,-b) for a,b in combinations(row,2))
        clauses.add((var(p,13,0),))
        bit = p[offsets.index(0)]
        for t in (10,11):
            for c in ((2,3) if bit else (4,5)):
                clauses.add((-var(p,t,c),))
    for w in product((0,1),repeat=3+max(offsets)-min(offsets)):
        pp = [tuple(w[i+d-min(offsets)] for d in offsets) for i in range(3)]
        for (i,t),(j,u),low in conflicts:
            for c in range(low,6):
                clauses.add(tuple(sorted({-var(pp[i],t,c),-var(pp[j],u,c)})))
    with Glucose4(bootstrap_with=sorted(clauses)) as S:
        ok = S.solve()
        print("table offsets",offsets,"SAT",ok,"clauses",len(clauses),flush=True)
        if not ok:
            continue
        pos = set(S.get_model())
        T = {p:tuple(next(c for c in range(6) if var(p,t,c) in pos)
                     for t in range(14)) for p in patterns}
    for p,row in T.items():
        print(''.join(map(str,p)), ''.join(map(str,row)),flush=True)
    words_checked = 0
    for w in product((0,1),repeat=3+max(offsets)-min(offsets)):
        rows = [T[tuple(w[i+d-min(offsets)] for d in offsets)] for i in range(3)]
        check(E,[rows[i][t] for i,t in labels])
        words_checked += 1
    print("open patches independently checked",words_checked)
    for k in range(3,9):
        F, lbl = patch(k,True)
        for bits in product((0,1),repeat=k):
            rows = [T[tuple(bits[(i+d)%k] for d in offsets)] for i in range(k)]
            for i,row in enumerate(rows):
                b = bits[i]
                assert row[13] == 0 and {row[10],row[11]} <= {1,2+2*b,3+2*b}
            check(F,[rows[i][t] for i,t in lbl])
        print("cyclic length",k,"checked",2**k,flush=True)
    break
```
