```python
from fractions import Fraction as F
from collections import defaultdict
from scipy.optimize import linprog
from scipy.sparse import csr_matrix
import numpy as np

# Keep the seed construction from turn 1: c=2t, r=t, d=3t,
# with reversed diagonals in cells 0 and floor(m/2).
# Optimize the palette, not just feasibility at the proposed bound.
# Normalize palette minus twice the vertex mass to 1. If the optimum
# vertex mass is B, then chi_f = 2 + 1/B.
def experiment(t, m):
    H, K = 2*m, 2*m+1
    paths = []
    for i in range(m):
        j = (i+1) % m
        paths.extend([(i,j,1), (m+i,m+j,1), (H,i,2*t), (K,m+i,2*t),
                      (i,m+i,t)])
        paths.append((j,m+i,3*t) if i in (0,m//2) else (i,m+j,3*t))

    bags = []
    states = []
    n = 1  # column zero is B
    for i in range(1,m-1):
        vs = [H,K,0,m,i,m+i,i+1,m+i+1]
        bag = sum(1 << v for v in vs)
        forbidden = [(1<<u)|(1<<v) for u,v,L in paths
                     if L == 1 and (bag>>u)&1 and (bag>>v)&1]
        patterns = [0]
        for v in vs:
            patterns += [p|(1<<v) for p in patterns]
        st = {}
        for p in patterns:
            if not any((p&e) == e for e in forbidden):
                st[p] = n
                n += 1
        bags.append(bag)
        states.append(st)

    eq, er, ub, ur = [], [], [], []
    def add(rows, rhs, d, b):
        rows.append(d)
        rhs.append(b)

    add(eq, er, {0:-2, **{c:1 for c in states[0].values()}}, 1)
    for i in range(len(bags)-1):
        sep = bags[i] & bags[i+1]
        rows = defaultdict(dict)
        for j, sign in ((i,1), (i+1,-1)):
            for p,c in states[j].items():
                rows[p&sep][c] = sign
        for row in rows.values():
            add(eq, er, row, 0)

    def event(mask, sign):
        i = next(i for i,bag in enumerate(bags) if bag & mask == mask)
        return {c:sign for p,c in states[i].items() if p & mask == mask}

    for v in range(2*m+2):
        add(eq, er, {0:-1, **event(1<<v, 1)}, 0)
    for u,v,L in paths:
        if L == 1:
            continue
        uv = (1<<u)|(1<<v)
        # Even 2s: B-intersection <= s. Odd 2s+1: intersection <= s.
        row = event(uv, 1 if L%2 else -1)
        if not L%2:
            row[0] = 1
        add(ub, ur, row, L//2)

    def mat(rows):
        ix, jx, val = [], [], []
        for i,row in enumerate(rows):
            for j,a in row.items():
                ix.append(i); jx.append(j); val.append(a)
        return csr_matrix((val,(ix,jx)),shape=(len(rows),n))

    c = np.zeros(n)
    c[0] = -1
    res = linprog(c, A_ub=mat(ub), b_ub=ur, A_eq=mat(eq), b_eq=er,
                  bounds=(0,None), method="highs-ds")
    assert res.success, res.message
    def rat(vec, lim):
        return [F(float(x)).limit_denominator(lim) if x else 0 for x in vec]
    def dot(row, x):
        return sum(a*x[j] for j,a in row.items())
    primal = dual = None
    for lim in (1000, 100000, 10000000):
        if primal is None:
            x = rat(res.x, lim)
            if (min(x) >= 0 and all(dot(r,x)==b for r,b in zip(eq,er))
                    and all(dot(r,x)<=b for r,b in zip(ub,ur))):
                primal = x[0]
        if dual is None:
            y, z = rat(res.eqlin.marginals,lim), rat(res.ineqlin.marginals,lim)
            slack = [-1]+[0]*(n-1)
            for row,a in zip(eq+ub,y+z):
                if a:
                    for j,v in row.items():
                        slack[j] -= a*v
            if max(z) <= 0 and min(slack) >= 0:
                dual = -sum(a*b for a,b in zip(y+z,er+ur))
        if primal is not None and primal == dual:
            break
    if primal is not None and primal == dual:
        chi = 2+1/primal
        print(f"t={t} m={m}: exact chi_f={chi}; gap below conjecture="
              f"{F(4*t-1,2*t-1)-chi}", flush=True)
    else:
        print(f"t={t} m={m}: exactly certified B interval [{primal},{dual}]; "
              f"numerical B={-res.fun:.12g}", flush=True)

for m in (11,13,15,17,19,21):
    for t in range(2,(m-2)//4+1):
        experiment(t,m)
```
