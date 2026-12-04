```python
from itertools import combinations, combinations_with_replacement, product
from collections import Counter
from math import comb, prod

w = (48, 48, 30, 15, 6, 0, 0)
q = comb(11, 3)
scores = {}
for x in combinations_with_replacement(range(12), 4):
    if sum(x) != 22:
        continue
    p = [1]
    for a in x:
        f = [comb(a, j) * comb(11-a, 3-j) for j in range(4)]
        u = [0] * (len(p) + 3)
        for i, t in enumerate(p):
            for j, b in enumerate(f):
                u[i+j] += t*b
        p = u
    assert sum(p) == q**4
    scores[x] = sum(t*w[min(i,12-i)] for i,t in enumerate(p))
M = max(scores.values())
print("profiles", len(scores), "maximum", M, "maximizers",
      [x for x in scores if scores[x] == M],
      "runner-up", max(s for s in scores.values() if s < M))
print("15M, 48q^4, conditional lower bound on selections:",
      15*M, 48*q**4, q**5 - (15*q*M)//48)
print("new (n2,n3,n4):", [(a,b,c) for a,b,c in product(range(16), repeat=3)
      if a+b+c <= 15 and 30*a+15*b+6*c < 48 <= 30*a+16*b+6*c])

# A Hall witness has |S|+|T|=16 and no arc S->T. Put A=S\T, B=T\S,
# I=S&T and R=V\(S|T). I is independent, |I|=|R|+1 <=3.
# Forced directions are B->I->A and B->A on cross-class pairs.
# A cut is the same construction with I empty and A,B nonempty.
# Reversing all arcs lets us take |A|<=|B| in both tests.
rows = [v for v in product(range(4), repeat=4) if sum(v)==3]
shapes = {"Hall":Counter(), "cut":Counter()}
types = {"Hall":set(), "cut":set()}
for rr in combinations_with_replacement(rows, 5):
    a,b,i,r = map(sum,zip(*rr))
    if r > 2 or a>b:
        continue
    if i == 0 and a:
        mode = "cut"
    elif i == r+1 and sum(row[2]>0 for row in rr)==1:
        mode = "Hall"
    else:
        continue
    # Maximum total outdegree of A and indegree of B.
    def capacity(col, h):
        return comb(h,2) + h*r - sum(comb(z[col],2)+z[col]*z[3] for z in rr)
    ca, cb = capacity(0,a), capacity(1,b)
    if max(0,(5*a-ca+1)//2) + max(0,(5*b-cb+1)//2) > 3:
        continue
    cells = [(k,g) for k,row in enumerate(rr) for g,n in enumerate(row) for _ in range(n)]
    possible = []
    for k,g in cells:
        outs = ins = 0
        for l,j in cells:
            if k == l:
                continue
            rank = (0,2,1,3)
            free = g==3 or j==3 or g==j
            outs += free or rank[g]>rank[j]
            ins += free or rank[g]<rank[j]
        possible.append(min(outs,ins))
    if min(possible)<3:
        continue
    forced = {v for v,m in enumerate(possible) if m<5}
    if len(forced)>3:
        continue
    seen = set()
    for extra in combinations(sorted(set(range(15))-forced),3-len(forced)):
        exc = sorted(forced.union(extra))
        assignment = tuple(cells[v] for v in exc)
        if assignment in seen:
            continue
        seen.add(assignment)
        if 5*a-2*sum(g==0 for k,g in assignment)>ca:
            continue
        if 5*b-2*sum(g==1 for k,g in assignment)>cb:
            continue
        mult = tuple(sorted(Counter(k for k,g in assignment).values(),reverse=True))
        shapes[mode][(mult,r,a,b)] += 1
        types[mode].add((rr,assignment))
for mode in ("Hall","cut"):
    print(mode, "class-table/exception allocations surviving necessary bounds:", len(types[mode]))
    for key,count in sorted(shapes[mode].items()):
        print("  (exception multiplicities, deletions, |A|, |B|)",key,count)
```
