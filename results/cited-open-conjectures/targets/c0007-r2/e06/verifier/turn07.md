```python
from itertools import combinations
from collections import Counter
from math import comb
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool

def path_edges(S):
    walk = [S[0], S[5], S[1], S[4], S[2], S[3]]
    return [tuple(sorted(e)) for e in zip(walk, walk[1:])]

def direct(n, k):
    E = list(combinations(range(n), 2))
    X = {e:i for i,e in enumerate(E, 1)}
    C = [[-X[e] for e in combinations(S, 2)] for S in combinations(range(n), k)]
    P = [[X[e] for e in path_edges(S)] for S in combinations(range(n), 6)]
    return E, C, P

# An AP6-free graph has at most ex(n) blue edges: peel one edge
# per nonempty column (smallest left endpoint), then per nonempty row
# (largest right endpoint), then column, then row. Any surviving edge
# can be extended backwards through the four rounds to a blue AP6.
# Round t uses at most n-t groups: the prior column rounds raised the
# minimum left endpoint and the prior row rounds lowered the maximum right.
def ex(n):
    return sum(n-t for t in range(1,5))

E, C, P = direct(12, 3)
hist = Counter()
with Solver(name='cadical195', bootstrap_with=C+P) as s:
    while s.solve():
        m = s.get_model()[:len(E)]
        hist[sum(lit>0 for lit in m)] += 1
        s.add_clause([-lit for lit in m])
print("12-vertex triangle-free red templates by red edge count:", sorted(hist.items()))
E, C, P = direct(13, 3)
with Solver(name='cadical195', bootstrap_with=C+P) as s:
    assert s.solve() is False

# Independently bound the red degree in the 25-vertex problem.
# In a 19-vertex K4/AP6 avoider red degrees are <=12 by the n=13
# result, and at least one is 12 by the peeling edge bound.
assert 2*(comb(19,2)-ex(19)) > 19*11
# S = 12 red neighbors of a degree-12 pivot; T = its 6 blue neighbors.
# w_i counts blue edges from i in T to S. The 13-vertex peeling bound
# gives w_i <= 5. Each red degree in T is <= w_i by the degree cap.
# If T contains r red edges, then total w_i <= 8+r by counting blue
# edges in S, at the pivot, and in T.
blueS = comb(12,2)-max(hist)
cap = ex(13)-blueS
bias = ex(19)-blueS-6-comb(6,2)
assert (cap,bias)==(5,8)
v = IDPool()
T = range(6)
x = {e:v.id() for e in combinations(T,2)}
w = [[v.id() for _ in range(cap)] for i in T]
F = []
def atmost(lits, b, guard=()):
    if b < 0:
        F.append(list(guard))
    elif b < len(lits):
        F.extend(list(guard)+c for c in CardEnc.atmost(
            lits, b, vpool=v, encoding=EncType.seqcounter).clauses)
for i in T:
    for a,b in zip(w[i],w[i][1:]):
        F.append([-b,a])
    atmost([s for e,s in x.items() if i in e]+[-a for a in w[i]], cap)
atmost(sum(w,[])+[-s for s in x.values()], bias+len(x))
for S in combinations(T,5):
    F.append([x[e] for e in combinations(S,2)])  # blue K5 plus pivot
for S in combinations(T,4):
    F.append([-x[e] for e in combinations(S,2)])
for t, need in [(2,7),(3,12)]:
    # A red pair has <=5 common red neighbors in S (these form a
    # blue clique); a red triangle has no common red neighbor in S.
    for A in combinations(T,t):
        L = [-lit for i in A for lit in w[i]]
        atmost(L,len(L)-need,[-x[e] for e in combinations(A,2)])
with Solver(name='cadical195', bootstrap_with=F) as s:
    ans=s.solve()
    print("19-vertex necessary neighborhood conditions SAT:",ans)
    assert ans is False
# Consequently any 27-vertex K5/AP6 avoider has max red degree <=18.
print("27 vertices: minimum red degree sum",2*(comb(27,2)-ex(27)),
      "exceeds maximum",27*18)

M = 0x129b2ca6e6db0700
pair_index = {e:i for i,e in enumerate(combinations(range(12),2))}
def red(i,j):
    return i//12 != j//12 or bool((M>>pair_index[i%12,j%12])&1)
V = range(24)
print("24 red join exact counts:",
      sum(all(red(*e) for e in combinations(S,2)) for S in combinations(V,5)),
      sum(not any(red(*e) for e in path_edges(S)) for S in combinations(V,6)))
E,C,P = direct(25,5)
print("25 unrestricted formula (variables, clique clauses, path clauses):",
      len(E), len(C), len(P))
print("Independently established interval: [25,27]. The n=19 UNSAT result is not n=25 UNSAT.")
```
