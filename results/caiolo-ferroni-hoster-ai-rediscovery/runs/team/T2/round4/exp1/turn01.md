```python
from itertools import combinations, product
from functools import cache
from collections import Counter
from fractions import Fraction
from math import comb
from scipy.optimize import linprog

edges = list(combinations(range(4), 2))
graphic = {}
for p in product(range(4), repeat=4):
    x = sum(1 << i for i, (u, v) in enumerate(edges) if p[u] == p[v])
    graphic[x] = 4 - len(set(p))
uniform = {0: 0, 1: 1, 2: 1, 4: 1, 8: 1, 15: 2}
rank = {k | (u << 6) | (v << 10): r + s + v.bit_count()
        for k, r in graphic.items() for u, s in uniform.items() for v in range(8)}
levels = [sorted(x for x in rank if rank[x] == r) for r in range(9)]
E, = levels[8]
F = levels[5]
B = levels[6] + levels[7]
print("D rank counts:", list(map(len, levels)))
assert len(B) == 85

def typ(x):
    return ((x & 63).bit_count(), uniform[(x >> 6) & 15], (x >> 10).bit_count())

@cache
def flags(x, J):
    if not J:
        return 1
    r = J.bit_length()
    return sum(flags(y, J ^ (1 << (r-1))) for y in levels[r] if x & y == y)

def gamma(f):
    h = list(f)
    for i in range(5):
        for j in range(32):
            if j & (1 << i):
                h[j] -= h[j ^ (1 << i)]
    return tuple(sum(h[31 ^ S] for S in range(16)
                     if not (S & (S << 1)) and S.bit_count() == k) for k in range(3))

def H(g):
    return tuple(sum(v * comb(5-2*i, j-i) for i, v in enumerate(g)
                     if 0 <= j-i <= 5-2*i) for j in range(6))

def L(g):
    a,b,c = g
    return 16*a - 4*b + c

base = gamma([flags(E,j) for j in range(16)] +
             [sum(flags(f,j) for f in F) for j in range(16)])
covered = [[i for i,f in enumerate(F) if f & x == f] for x in B]
covermask = [sum(1 << i for i in row) for row in covered]
delta = [gamma([0]*16 + [flags(x,j) - sum(flags(F[i],j) for i in row)
                          for j in range(16)]) for x,row in zip(B,covered)]
print("baseline gamma, H*, L:", base, H(base), L(base))
bt = sorted(set(map(typ,B)), key=lambda t: (rank[next(x for x in B if typ(x)==t)],t))
reps = [next(i for i,x in enumerate(B) if typ(x)==t) for t in bt]
for t,i in zip(bt,reps):
    ids = [j for j,x in enumerate(B) if typ(x)==t]
    assert all(delta[j]==delta[i] for j in ids)
    print("block rank,type,count,covered,delta,w:", rank[B[i]],t,len(ids),
          len(covered[i]),delta[i],L(delta[i]))

for k in range(4):
    seen = set()
    n = 0
    mindisc = maxL = None
    for ids in combinations(range(len(B)),k):
        if any(covermask[i] & covermask[j] for i,j in combinations(ids,2)):
            continue
        n += 1
        g = tuple(v+sum(delta[i][j] for i in ids) for j,v in enumerate(base))
        seen.add(g)
        a,b,c = g
        D = b*b - 4*a*c
        if mindisc is None or D < mindisc[0]:
            mindisc = (D,g,[B[i] for i in ids],H(g))
        if maxL is None or L(g) > maxL[0]:
            maxL = (L(g),g,[B[i] for i in ids])
    print("size,count,distinct,min discriminant witness,max L witness:",
          k,n,len(seen),mindisc,maxL)

ft = sorted(set(map(typ,F)))
N = [sum(typ(f)==t for f in F) for t in ft]
A = [[sum(typ(F[j])==t for j in covered[i]) for t in ft] for i in reps]
w = [L(delta[i]) for i in reps]
res = linprog(N, A_ub=[[-a for a in row] for row in A], b_ub=[-v for v in w],
              bounds=(0,None),method="highs")
assert res.success, res.message
y = [Fraction(float(t)).limit_denominator(100000) for t in res.x]
slack = [sum(n*p for n,p in zip(row,y))-v for row,v in zip(A,w)]
assert min(y) >= 0 and min(slack) >= 0
for i in range(len(B)):
    assert sum(y[ft.index(typ(F[j]))] for j in covered[i]) >= L(delta[i])
print("rank-5 types, multiplicities, prices:", [(t,n,str(p)) for t,n,p in zip(ft,N,y)])
print("price slacks:", list(map(str,slack)))
print("unrestricted exact LP upper bound on L:",L(base)+sum(n*p for n,p in zip(N,y)))
```

