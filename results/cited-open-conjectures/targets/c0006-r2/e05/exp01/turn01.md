```python
from itertools import combinations, islice
from math import comb
from pysat.solvers import Solver

n = 27
V = range(n)
walk = (0, 11, 1, 10, 2, 9, 3, 8, 4, 7, 5, 6)

# Phase hint only: blue means equal or consecutive letters on A-B-C-D-E-A.
word = "BA" * 5 + "B" + "E" * 6 + "CD" * 5
typ = ["ABCDE".index(c) for c in word]
hint = [[(a-b) % 5 in (2, 3) for b in typ] for a in typ]
v0 = next(i for i in V if sum(hint[i]) == 11)
s0 = [j for j in V if hint[v0][j]]

cnf, phase = [], [False]
def var(value):
    phase.append(bool(value))
    return len(phase)-1

def one(xs):
    cnf.append(xs)
    cnf.extend([-a, -b] for a, b in combinations(xs, 2))

edge = [[0]*n for _ in V]
for i, j in combinations(V, 2):
    edge[i][j] = edge[j][i] = var(hint[i][j])
for i, j, k in combinations(V, 3):
    cnf.append([-edge[i][j], -edge[i][k], -edge[j][k]])

v = [var(i == v0) for i in V]
one(v)
member = [var(i in s0) for i in V]
for i in V:
    cnf.append([-v[i], -member[i]])
    for j in V:
        if i != j:
            cnf.extend(([-v[i], -member[j], edge[i][j]],
                        [-v[i], member[j], -edge[i][j]]))
for i, j in combinations(V, 2):
    cnf.append([-member[i], -member[j], -edge[i][j]])

# pos[t][i] means the t-th neighbour in increasing order occupies i.
pos = [{i: var(i == s0[t]) for i in range(t, n-11+t+1)} for t in range(11)]
for t, row in enumerate(pos):
    one(list(row.values()))
    for i, p in row.items():
        cnf.append([-p, member[i]])
        if t:
            cnf.extend([-p, q] for j, q in pos[t-1].items() if j >= i)
for i in V:
    cnf.append([-member[i]] + [row[i] for row in pos if i in row])

for x in V:
    before, red_to = [], []
    for t, row in enumerate(pos):
        b, h = var(s0[t] < x), var(hint[x][s0[t]])
        before.append(b)
        red_to.append(h)
        for i, p in row.items():
            cnf.append([-p, b if i < x else -b])
            if x == i:
                cnf.append([-p, -h])
            else:
                e = edge[x][i]
                cnf.extend(([-p, -h, e], [-p, h, -e]))
    for r in range(12):
        # If outsider x has rank r, an incident path edge must be red.
        clause = [member[x]]
        if r:
            clause.append(-before[r-1])
        if r < 11:
            clause.append(before[r])
        for a, b in zip(walk, walk[1:]):
            if r in (a, b):
                u = b if a == r else a
                clause.append(red_to[u - int(u > r)])
        cnf.append(clause)

def paths(red):
    def extend(path, lo, hi, high, need):
        if not need:
            yield path
            return
        choices = range(lo+need-1, hi+1) if high else range(lo, hi-need+2)
        for y in choices:
            if not red[path[-1]][y]:
                yield from extend(path+(y,), lo if high else y+1,
                                  y-1 if high else hi, not high, need-1)
    for x in range(n-11):
        yield from extend((x,), x+1, n-1, True, 11)

def exhaustive12(red):
    count = 0
    for a,b,c,d,e,f,g,h,i,j,k,l in combinations(V, 12):
        if not (red[a][l] or red[l][b] or red[b][k] or red[k][c]
                or red[c][j] or red[j][d] or red[d][i] or red[i][e]
                or red[e][h] or red[h][f] or red[f][g]):
            count += 1
    return count

print("selector CNF:", len(phase)-1, "variables,", len(cnf), "clauses", flush=True)
for attempt in range(3):
    with Solver(name="m22", bootstrap_with=cnf) as sat:
        if attempt:
            # No units or assumptions fixing any vertex, rank, edge, or order.
            assert all(any(phase[abs(z)] == (z > 0) for z in c) for c in cnf)
            sat.set_phases([i if phase[i] else -i for i in range(1, len(phase))])
        assert sat.solve()
        true = {z for z in sat.get_model() if z > 0}
    red = [[edge[i][j] in true for j in V] for i in V]
    bad = list(islice(paths(red), 64))
    print("round", attempt+1, "blue AP12 violations returned:", len(bad), flush=True)
    if bad:
        for p in bad:
            cnf.append([edge[i][j] for i, j in zip(p, p[1:])])
        continue

    triangles = sum(red[i][j] and red[i][k] and red[j][k]
                    for i,j,k in combinations(V, 3))
    ap12 = exhaustive12(red)
    anchor = next(i for i in V if v[i] in true)
    S = [j for j in V if red[anchor][j]]
    assert len(S) == 11 and triangles == ap12 == 0
    print("red MC3:", triangles, "of", comb(n,3), "; blue AP12:", ap12, "of", comb(n,12))
    print("red edges:", sum(map(sum, red))//2, "; red degrees:", list(map(sum, red)))
    print("anchor (1-based):", anchor+1, "; S:", [j+1 for j in S])
    print("matches five-letter construction:", red == hint, "; word:", word)
    print("hex red row masks:", " ".join(format(sum(1 << (j-i-1) for j in range(i+1,n)
                                                       if red[i][j]), "x") for i in V))
    break
else:
    # Independently check the explicit candidate even if phase selection differs.
    triangles = sum(hint[i][j] and hint[i][k] and hint[j][k]
                    for i,j,k in combinations(V,3))
    print("five-letter candidate:", word, "red MC3:", triangles,
          "blue AP12:", exhaustive12(hint))
```
