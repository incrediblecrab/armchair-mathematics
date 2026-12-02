```python
from itertools import combinations
from math import comb
from pysat.solvers import Glucose4

n, k = 26, 9
V = range(n)
pairs = list(combinations(V, 2))

def edge(i, j):
    return (i, j) if i < j else (j, i)

def cycle(S):
    return {edge(S[t-1], S[t]) for t in range(len(S))}

# A placement-independent certificate, obtained from actual 9-subsets.
A = tuple(range(10))
core = cycle(A)
forced = set()
for S in combinations(A, 9):
    missing = cycle(S) - core
    assert len(missing) == 1
    forced.update(missing)

# Insert one nonanchor x in every possible position relative to the linear cut.
# Retain 9-cycles for which the only edges not already red are incident to x.
x = 10
local = []
for h in range(11):
    order = A[:h] + (x,) + A[h:]
    demands = set()
    for S in combinations(order, 9):
        if x not in S:
            continue
        missing = cycle(S) - core
        if all(x in e for e in missing):
            assert len(missing) == 2
            demands.add(sum(1 << i for i, j in missing if j == x))
    hit = min(m.bit_count() for m in range(1 << 10)
              if all(m & d for d in demands))
    local.append((len(demands), hit))

# Every blue bd is either the earliest blue predecessor edge at d, or,
# having an earlier predecessor ad, must be the shortest blue right edge
# at b: any shorter bc would give exactly a,d,b,c.
high_slots = {d for b, d in pairs}
low_slots = {b for a, b, d in combinations(V, 3)}
upper = len(high_slots) + len(low_slots)
lower = len(forced) + (n-10)*min(hit for _, hit in local)
print("forced anchor blues:", sorted(forced))
print("(pair demands, minimum incident blues) at all 11 insertions:", local)
print("blue edges required / allowed:", lower, upper)
print("labelled placements, restricted / unrestricted:",
      n*comb(10, 6)//10, comb(n, 10), flush=True)

# Full SAT instances; positive edge literal means red.
R = {e: t for t, e in enumerate(pairs, 1)}
F = [[R[a,d], R[b,d], R[b,c]] for a,b,c,d in combinations(V, 4)]
top = len(R)
P = R
for length in (2, 4, 8):
    Q = {}
    half = length//2
    for i, j in pairs:
        if j-i < length:
            continue
        if length < 8:
            top += 1
            Q[i,j] = consequence = top
        else:
            consequence = -R[i,j]
        for m in range(i+half, j-half+1):
            F.append([-P[i,m], -P[m,j], consequence])
    P = Q

# Z[r][i] selects i as the r-th anchor in the fixed linear order.
Z = []
for r in range(10):
    row = {}
    for i in range(r, r+n-10+1):
        top += 1
        row[i] = top
    Z.append(row)
    F.append(list(row.values()))
    F.extend([-u, -v] for u,v in combinations(row.values(), 2))

gaps = []
for r in range(10):
    for step in (1, 2):
        s = (r+step) % 10
        for i,u in Z[r].items():
            for j,v in Z[s].items():
                if i == j or (step == 1 and r < 9 and i >= j):
                    F.append([-u, -v])
                    continue
                col = R[edge(i,j)]
                F.append([-u, -v, col if step == 1 else -col])
                if step == 1 and (j-i) % n not in (2,3):
                    gaps.append([-u, -v])

def counts(red, N):
    blue4 = sum(not (red[a][d] or red[b][d] or red[b][c])
                for a,b,c,d in combinations(range(N), 4))
    red9 = sum(red[S[0]][S[-1]] and
               all(red[i][j] for i,j in zip(S, S[1:]))
               for S in combinations(range(N), 9))
    return red9, blue4

for label, extra in (("one or two per gap", gaps), ("arbitrary gaps", [])):
    with Glucose4(bootstrap_with=F+extra) as solver:
        solver.conf_budget(80000)
        ans = solver.solve_limited()
        print(label, "SAT status:", ans, "conflicts:", solver.accum_stats()["conflicts"],
              "vars / clauses:", top, len(F)+len(extra), flush=True)
        if ans:
            model = set(solver.get_model())
            red = [[False]*n for _ in V]
            for (i,j), v in R.items():
                red[i][j] = v in model
            print("anchors:", [next(i+1 for i,v in row.items() if v in model) for row in Z])
            print("red bits:", ''.join(str(int(red[i][j])) for i,j in pairs))
            print("direct MC9, AP4 counts:", counts(red, n), flush=True)
assert lower > upper

# Check whether the edge bound already settles this same parameter without
# anchors. Clockwise red neighbours have at most k-2 increasing-path ranks;
# each rank is a blue clique, hence has at most three vertices.
min_blue_degree = n-1-3*(k-2)
print("without anchors: minimum blue degree, minimum edges, maximum edges:",
      min_blue_degree, (n*min_blue_degree+1)//2, upper)

# Independently check the supplied same-parameter lower construction at 25.
N = n-1
red = [[True]*N for _ in range(N)]
triples = [tuple(range(i,i+3)) for i in range(2,23,3)]
blue = {(0,1), (23,24), (0,2), (0,3), (0,23), (1,23), (1,24), (22,24)}
for T in triples:
    blue.update(combinations(T, 2))
for T,U in zip(triples, triples[1:]):
    blue.update((T[-1], j) for j in U[:2])
for i,j in blue:
    red[i][j] = red[j][i] = False
print("25-vertex lower witness: MC9, AP4 counts:", counts(red,N),
      "over", comb(N,9), comb(N,4), "subsets")
```
