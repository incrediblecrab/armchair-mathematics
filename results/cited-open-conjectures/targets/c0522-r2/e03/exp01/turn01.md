```python
from itertools import combinations as C, combinations_with_replacement as CR
from pysat.formula import IDPool
from pysat.solvers import Solver

# Delete xy in a matchable eight-set, then remove a Tutte barrier of size t.
# There are exactly t+2 odd components: restoring xy must repair the barrier.
# Absorb even components into odd ones, keeping x and y in distinct parts.
profiles = set()
for t in range(4):
    n = 8 - t
    for sizes in CR((1, 3, 5, 7), t + 2):
        if sum(sizes) != n:
            continue
        for i, a in enumerate(sizes):
            for j, b in enumerate(sizes):
                if i == j:
                    continue
                rest = tuple(sizes[h] for h in range(len(sizes)) if h not in (i, j))
                # All cross pairs except xy must be in H. Apply Delta(H)<=5.
                degrees = [n-a-1, n-b-1] + [n-a]*(a-1) + [n-b]*(b-1)
                for s in rest:
                    degrees.extend([n-s]*s)
                if max(degrees) <= 5:
                    profiles.add((t, a, b, rest))

print("t, size of x-part, size of y-part, other sizes, forced common H-neighbors")
for t, a, b, rest in sorted(profiles):
    print(t, a, b, rest, sum(rest))
assert {(a,b) for t,a,b,_ in profiles if not t} == {(3,5),(5,3)}
assert all(sum(r) >= 2 and (sum(r) != 2 or r == (1,1))
           for t,a,b,r in profiles if t)

# A 3+5 witness creates two degree-five twins. Test a stronger rooted
# obstruction, without requiring the missing edge to have distance three.
# Fix the twins 0,1 with common neighborhood B of size five; W has size nine.
# For w in W, the G-edge 0w needs a witness. If c(w)=|N_H(w) & B| < 2,
# only a 3+5 witness works. If 0 is on the five-side, a saturated vertex
# p in B needs four common neighbors with w, impossible: p already has
# neighbors 0,1, neither adjacent to w. If 0 is on the three-side, the
# other two vertices p,q on its side each neighbor w and four members of B.
# Neither can be in B (it would also neighbor both twins), or be a twin.
# Thus each low w requires two distinct helpers in W, each having c>=4;
# no helper can serve two w's because Delta(H)<=5.
pool = IDPool()
cnf = []
def ge(xs, k):
    v = pool.id()
    for sub in C(xs, len(xs)-k+1):
        cnf.append([-v, *sub])
    for sub in C(xs, k):
        cnf.append([v, *(-a for a in sub)])
    return v

W = range(9)
rows = [[pool.id() for _ in range(5)] for w in W]
for col in zip(*rows):
    for four in C(col, 4):
        cnf.append([-v for v in four])  # each member of B already neighbors 0,1
two = [ge(row, 2) for row in rows]
four = [ge(row, 4) for row in rows]
for threshold in (two, four):
    for u,v in zip(threshold, threshold[1:]):
        cnf.append([-u,v])  # relabel W by nondecreasing c(w)

helping = {(w,p):pool.id() for w in W for p in W if p != w}
for w in W:
    hs = [helping[w,p] for p in W if p != w]
    cnf.append([two[w], ge(hs, 2)])
    for p in W:
        if p != w:
            cnf.append([-helping[w,p], four[p]])
for p in W:
    for u,v in C([helping[w,p] for w in W if w != p], 2):
        cnf.append([-u,-v])

with Solver(name="g4", bootstrap_with=cnf) as sat:
    result = sat.solve()
    print("degree-five twin obstruction (relaxation):", "SAT" if result else "UNSAT",
          "variables", pool.top, "clauses", len(cnf), flush=True)
    if result:
        m = set(sat.get_model())
        print("row counts:", [sum(v in m for v in row) for row in rows])

# Independent exact check of the projection to sorted row counts.
capacitated = [c for c in CR(range(6), 9) if sum(c) <= 5*(5-2)]
survive = [c for c in capacitated if sum(v>=4 for v in c) >= 2*sum(v<2 for v in c)]
print("sorted row-count vectors: within column budget", len(capacitated),
      "also within helper budget", len(survive))
```
