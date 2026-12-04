```python
from itertools import combinations
from collections import Counter
from fractions import Fraction

E = frozenset(range(1, 9))
def subsets(S, k):
    return [frozenset(I) for I in combinations(sorted(S), k)]

A, B, C, D = [frozenset({i, i+1}) for i in (1, 3, 5, 7)]
bad = {A|B, A|C, A|D, B|C, B|D}
bases = set(subsets(E, 4)) - bad
pairs = subsets(E, 2)

def contraction(S):
    r = max(len(I & S) for I in bases)
    return r, Counter(I-S for I in bases if len(I & S) == r)

# q_R = e_2(y), with y_G = sum_{i in G} x_i. Recover its parallel classes.
classes = {}
for R in pairs:
    groups = {frozenset(j for j in E-R if i == j or R|{i,j} in bad) for i in E-R}
    assert set.union(*(set(G) for G in groups)) == E-R
    assert sum(map(len, groups)) == len(E-R)
    q = Counter(frozenset({i,j}) for G,H in combinations(groups,2) for i in G for j in H)
    assert contraction(R) == (2, q)
    classes[R] = groups

# Parent candidate: direct sum over R of H_R = [[s,y^T],[y,s I]], s=sum y.
# Normalize by congruence at 1. Before congruence ker H_R(1_S) is
# full if S touches no group, span(1,-e_G) if it touches just G, else zero.
# On the line, (1,-e_G)^T H_R(x) (1,-e_G) = 2 sum_{i in E-R-G} x_i.
dims = {}
shape_counts = Counter()
for k in range(2, 9):
    for S in subsets(E, k):
        rank, q = contraction(S)
        full, lines = [], []
        for R, groups in classes.items():
            touched = [G for G in groups if G & S]
            if not touched:
                full.append(R)
            elif len(touched) == 1:
                lines.append(E-R-touched[0])
        if rank == 2:
            assert full == [S]
            # Each extra line is redundant on s >= ||y|| since s-y_G >= 0.
            assert all(J in {E-S-G for G in classes[S]} for J in lines)
        elif rank == 3:
            assert not full and lines
            # Every normalized line then gives the same scalar q(x)/q(1).
            assert all(q == Counter({frozenset({i}): next(iter(q.values())) for i in J})
                       for J in lines)
        else:
            assert not full and not lines and set(q) == {frozenset()}
        dims[S] = sum(1+len(classes[R]) for R in full) + len(lines)
        shape_counts[(rank, dims[S])] += 1

print("parent size:", sum(1+len(g) for g in classes.values()))
print("(rank, kernel dimension): subset counts", sorted(shape_counts.items()))
for X,Y in combinations([A,B,C,D],2):
    print("union", sorted(X|Y), "kernel dimension", dims[X|Y])

# Strict separation: the simultaneous compression constraints alone need not
# give the original cone. Test a point inside every quadratic block.
x = {i: Fraction(-3,2) if i == 1 else Fraction(1) for i in E}
from math import prod
p_at_x = sum(prod(x[i] for i in I) for I in bases)
slacks = []
for groups in classes.values():
    y = [sum(x[i] for i in G) for G in groups]
    assert sum(y) > 0
    slacks.append(sum(y)**2 - sum(a*a for a in y))
assert min(slacks) > 0 and p_at_x < 0
print("minimum s^2-||y||^2:", min(slacks), "p(x):", p_at_x, "p(1):", len(bases))
```
