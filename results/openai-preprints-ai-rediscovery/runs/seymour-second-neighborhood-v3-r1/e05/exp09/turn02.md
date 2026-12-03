```python
from itertools import product, combinations
from functools import reduce
from math import gcd, lcm
from collections import Counter
import sympy as sp

n = 4
width = [[0 if i == j else 1 + (i == 3 and j == 2) for j in range(n)] for i in range(n)]
# Translate layer origins to set the three offsets 0 -> j to zero.
dim = sum(map(sum, width)) - 3
zero = (0,) * dim
units = iter(tuple(int(i == k) for i in range(dim)) for k in range(dim))
A = [[[(zero if i == 0 else next(units)) for _ in range(width[i][j])]
      for j in range(n)] for i in range(n)]
def add(a,b): return tuple(x+y for x,y in zip(a,b))
def sub(a,b): return tuple(x-y for x,y in zip(a,b))
def prim(a):
    s = reduce(gcd,map(abs,a),0)
    if not s: return tuple(a)
    if next(x for x in a if x) < 0: s = -s
    return tuple(x//s for x in a)
def pairs(a): return [sub(x,y) for x,y in combinations(a,2)]
D = {prim(v) for row in A for a in row for v in pairs(a)}
D.update(prim(add(x,y)) for i,j in combinations(range(n),2) for x in A[i][j] for y in A[j][i])
T = [[A[i][j] + [add(x,y) for k in range(n) for x in A[i][k] for y in A[k][j]]
      for j in range(n)] for i in range(n)]
def positive_options(i):
    out = []
    for j in range(n):
        w = width[i][j]
        a = T[i][j]
        if w == 1 and len(a) == 3:
            out.append((j, (sub(a[0],a[1]),sub(a[0],a[2]))))
        if w == 2:
            assert len(a) == 4
            out.extend((j,(v,)) for v in pairs(a) if prim(v) not in D)
    return out
opts = [positive_options(i) for i in range(n)]
def coloring(forms, barred):
    best = len(forms)
    blocks = []
    def visit(i):
        nonlocal best
        if len(blocks) >= best: return
        if i == len(forms):
            best = len(blocks)
            return
        for b in blocks:
            if all(prim(sub(forms[i],x)) not in barred for x in b):
                b.append(forms[i]); visit(i+1); b.pop()
        blocks.append([forms[i]]); visit(i+1); blocks.pop()
    visit(0)
    return best
ys = sorted((v for v in product(range(5),repeat=n) if reduce(gcd,v)==1),key=lambda v:(sum(v),v))
def dual(q):
    return next((v for v in ys if all(sum(v[i]*q[i][j] for i in range(n)) <= 0 for j in range(n))),None)

counts = Counter()
where = Counter()
bounds = Counter()
miss = Counter()
pivs = Counter()
for chosen in product(*opts):
    js = tuple(j for j,es in chosen)
    E = sp.Matrix([e for j,es in chosen for e in es])
    rr,cs = E.rref()
    rs = E.T.rref()[1]
    pivs[abs(int(E.extract(rs,cs).det()))] += 1
    N = sp.Matrix.hstack(*E.nullspace())
    den = lcm(*(int(z.q) for z in N))
    B = [[int(z*den) for z in row] for row in N.tolist()]
    def proj(f): return tuple(sum(a*b for a,b in zip(f,c)) for c in zip(*B))
    barred = {prim(proj(d)) for d in D}
    if (0,) * N.cols in barred:
        counts["violates orientation/distinctness"] += 1
        continue
    Q = tuple(tuple(2*width[i][j] - coloring(list(set(map(proj,T[i][j]))),barred)
                    for j in range(n)) for i in range(n))
    y = dual(Q)
    counts["dual" if y else "needs refinement"] += 1
    where[js] += 1
    if y: bounds[Q,y] += 1
    else: miss[Q] += 1
print("options per row",list(map(len,opts)),"positive branches",counts)
print("nonempty by chosen positive columns:",where)
print("pivot minors of equality systems:",pivs)
print("bounds with exact dual:",bounds)
print("uncertified:",miss)
```
