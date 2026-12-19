```python
from collections import Counter, defaultdict
from itertools import combinations, product
from math import isqrt
import sympy as S

# Symbolic certificate for the whole family, followed by an exact attachment census.
b, t, r, h = S.symbols("b t r h")
k = b + 3*t + 4
twice_edges = k*(k-1) - 12*t
assert S.expand((k-2)**2 - (twice_edges-k+1) - (6*t-2*b-5)) == 0
assert S.expand((r+1)*h - (r+h)*h + (h-S.Rational(1,2))**2 - S.Rational(1,4)) == 0
print("Hong margin at k-2:", S.expand((k-2)**2 - (twice_edges-k+1)))
print("Maximum excess of (rho+1)h over (rho+h)h: 1/4")

b, t = 1, 2
k = b + 3*t + 4
cells = [(i,) for i in range(4)] + [tuple(range(4,4+b))]
cells += [tuple(range(4+b+j*t,4+b+(j+1)*t)) for j in range(3)]
Q = S.Matrix([[0,3,b,3*t], [1,2,b,t], [1,3,b-1,3*t], [1,1,b,3*t-1]])
P = Q.charpoly().as_poly()
rho_lo, rho_hi = P.intervals(eps=S.Rational(1,10**14))[-1][0]
print("Perron polynomial and isolating interval:", P.as_expr(), (rho_lo,rho_hi))

def core(switched):
    edges = []
    for u,v in combinations(range(k),2):
        if v < 4 or u >= 4 or v < 4+b:
            edges.append((u,v))
        elif (u in (0,1+(v-4-b)//t)) != switched:
            edges.append((u,v))
    deg = Counter(w for e in edges for w in e)
    return edges, deg

cores = [core(False),core(True)]
assert all(len(e)*2 == k*(k-1)-12*t for e,_ in cores)
delta = min(min(d.values()) for _,d in cores)
scale = 10**14

def states(edges,deg):
    out = defaultdict(list)
    for c in product(*(range(len(cell)+1) for cell in cells)):
        if sum(c) < max(1,4*delta+1-k):
            continue
        selected = {v for cell,j in zip(cells,c) for v in cell[:j]}
        d = [deg[v]+int(v in selected) for v in range(k)]
        old = Counter(d[u]*d[v] for u,v in edges)
        join = Counter(d[v] for v in selected)
        out[sum(c)].append((c,old,join))
    return out

left,right = [states(*g) for g in cores]
def weight_lb(hist):
    return sum(a*isqrt(scale**2//p) for p,a in hist.items())

def options(side,s,L):
    for c,old,join in side.get(s,()):
        hist = old + Counter({L*d:a for d,a in join.items()})
        yield weight_lb(hist),c,hist

records = []
for L in range(4*delta+1,2*k+1):
    m = 2*len(cores[0][0])+L
    rows = []
    for s in range(max(1,L-k), min(k,L-1)+1):
        for x,y in product(options(left,s,L),options(right,L-s,L)):
            rows.append((x[0]+y[0],x,y))
    low = min(row[0] for row in rows)
    gap_lo = S.Rational(low,scale)-1-rho_hi
    gap_hi = S.Rational(low+m,scale)-1-rho_lo
    print("L, count vectors, minimum gap in thousandths:",
          L,len(rows),(S.floor(1000*gap_lo),S.ceiling(1000*gap_hi)))
    records.extend((a,a+m,L,x,y) for a,x,y in rows if a <= low+m)

upper = min(row[1] for row in records)
finalists = [row for row in records if row[0] <= upper]
exact = set()
for _,_,L,x,y in finalists:
    hist = x[2]+y[2]
    exact.add(S.expand(sum(a/S.sqrt(p) for p,a in hist.items())))
assert len(exact) == 1
_,_,L,x,y = finalists[0]
print("Exact minimum R over survivors:", exact.pop())
print("Attaining L and counts (X1,X2,X3,X4,full,12,13,14; pairs switched on right):",
      L,x[1],y[1])
```
