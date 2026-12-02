```python
from itertools import accumulate
from math import comb

# Same splice for larger q. Collapse each gate to the one lane it fixes:
# R[i,j] = 1_{i+j<=k}, so L_q(k) = B^T R^(2q-1) A.
Q = 128
L = {(q, end): [] for q in range(1, Q + 1) for end in ("rim", "rung")}

def R(v):
    return list(accumulate(v))[::-1]

def residual_tables(K):
    M = [[int(i+j <= K) for j in range(K+1)] for i in range(K+1)]
    tables = {}
    for power in range(2, 6):
        M = [R(row) for row in M]
        if power in (3, 5):
            rim = [sum(row[:K-i+1]) for i, row in enumerate(M)]
            rung = [sum(M[i][K-z-i] for i in range(K-z+1)) for z in range(K+1)]
            tables[power+1] = rim, rung
    return tables

base = []
for k in range(Q+6):
    base.append(residual_tables(k))
    A, B, C, cube_rung = ([0]*(k+1) for _ in range(4))
    for K, table in enumerate(base):
        g = k-K  # absolute alternating difference between lower and upper rims
        for m, rim, rung in ((4, A, cube_rung), (6, B, C)):
            rk, zk = table[m]
            for j in range(K+1):
                rim[j] += rk[j]
                if g:
                    rim[j+g] += rk[j]
                rung[j] += (1 + bool(g))*zk[j]
    assert A == cube_rung and sum(B) == sum(C)
    v = R(A)
    for q in range(1, Q+1):
        if k <= q+5:
            L[q, "rim"].append(sum(a*b for a, b in zip(v, B)))
            L[q, "rung"].append(sum(a*b for a, b in zip(v, C)))
        if q < Q:
            v = R(R(v))

assert L[1,"rim"][:6] == [1,162,6196,105066,1056194,7384925]
assert L[1,"rung"][:6] == [1,156,5936,100746,1014311,7101226]
assert L[8,"rim"][12] == 509176881613282646046355
assert L[8,"rung"][12] == 490161197288903724210436

G = {}
for (q, end), counts in L.items():
    d, b = 10+2*q, 4+q
    h = [sum((-1)**i * comb(d+1, i) * counts[j-i] for i in range(j+1))
         for j in range(b+2)]
    assert h[b+1] == h[b-1]
    g = []
    for j in range(b+1):
        g.append(h[j] - sum(comb(2*b-2*i, j-i)*x for i, x in enumerate(g)))
    G[q, end] = g

for lo, hi in ((1,8), (9,Q)):
    arr = [(x,q,end,i) for (q,end),g in G.items() if lo<=q<=hi
           for i,x in enumerate(g) if i]
    print("q range", (lo,hi), "nonconstant entries",len(arr),
          "negative",sum(x<0 for x,*_ in arr), "zero",sum(x==0 for x,*_ in arr),
          "minimum (value,q,end,i)",min(arr), flush=True)
for q in (16,32,64,Q):
    for end in ("rim","rung"):
        g = G[q,end]
        print("q",q,end,"L(1)",L[q,end][1],"middle gamma",g[-1],flush=True)

# A degree-b gamma polynomial has b simple negative roots if gamma(-x)
# changes sign b times at ordered positive rational arguments. Only the
# choice of sample points is heuristic; each evaluated sign is exact.
def witnessed_roots(g, fine):
    n = len(g)-1
    rev = g[-2::-1]
    last, changes = 1, 0
    for e in range(-g[1].bit_length(), (1+g[-2]//g[-1]).bit_length()+1):
        grid = fine if e >= -20 else max(2, fine//8)
        shift = e - (grid.bit_length()-1)
        if shift < 0:
            coeff = [c << (-shift*j) for j,c in enumerate(rev,1)]
        for m in range(grid,2*grid):
            v = g[-1]
            if shift < 0:
                for c in coeff:
                    v = c-m*v
            else:
                x = m << shift
                for c in rev:
                    v = c-x*v
            sg = (v>0)-(v<0)
            if sg:
                changes += sg != last
                last = sg
    return changes + (last != (-1)**n)

uncertified = []
for (q,end),g in G.items():
    if min(g)<=0:
        print("sign candidate",q,end,"L",L[q,end],"gamma",g,flush=True)
        continue
    for fine in (8,32,128):
        roots = witnessed_roots(g,fine)
        if roots == len(g)-1:
            break
    else:
        uncertified.append((q,end,roots,len(g)-1))
    if q in (32,64,96,128) and end=="rung":
        print("root certificates through q",q,"unresolved",uncertified,flush=True)
```
