```python
from itertools import product, combinations
from functools import lru_cache

N = 11
def adj(i, j):
    return int(3 <= (i-j) % N <= 8)

Q = [[4-6*adj(i,j)-3*adj(i,j)*((i < 2) != (j < 2))
      for j in range(N)] for i in range(N)]
V = [(1,)*N] + [tuple(2*x for x in c) for c in product(range(2),repeat=N)
    if c[0]+c[1] == 1 and all(c[i]+c[(i+1)%N] >= 1 for i in range(N))
    and all(not (c[i-1] and c[i] and c[(i+1)%N]) for i in range(N))]
unit = [tuple(int(i == j) for j in range(N)) for i in range(N)]
def dot(x,y):
    return sum(a*b for a,b in zip(x,y))
@lru_cache(None)
def Qx(x):
    return tuple(dot(q,x) for q in Q)

F = range(2,N)
triangles = [t for t in combinations(F,3) if all(adj(i,j) for i,j in combinations(t,2))]
sums = [sum(Qx(v)[i] for i in t) for v in V for t in triangles]
print("vertices, complement triangles, minimum triangle coefficient:",
      len(V),len(triangles),min(sums),flush=True)
assert min(sums) >= 0

def check(M, depth=0):
    # Return node count and maximum depth. Every matrix entry is an integer.
    keep = [i for i,row in enumerate(M) if min(row)<0]
    if not keep:
        return 1,depth
    M = [[M[i][j] for j in keep] for i in keep]
    n = len(M)
    assert all(M[i][i]>=0 for i in range(n))
    if depth >= 32:
        raise ArithmeticError("depth limit")
    # Most negative normalized off-diagonal; compare fractions exactly.
    p,q = -1,1
    for i in range(n):
        for j in range(i):
            if M[i][j] < 0:
                a,b = M[i][j]**2,M[i][i]*M[j][j]
                if a*q > p*b:
                    p,q,I,J = a,b,i,j
    row = [x+y for x,y in zip(M[I],M[J])]
    diag = row[I]+row[J]
    stats = []
    for k in (I,J):
        T = [r[:] for r in M]
        for t in range(n):
            T[k][t] = T[t][k] = row[t]
        T[k][k] = diag
        stats.append(check(T,depth+1))
    return 1+sum(s[0] for s in stats),max(s[1] for s in stats)

# Direct cone test: no KKT reduction, matrix inverse, or floating point.
total = maxdepth = 0
for i,j in combinations(F,2):
    if adj(i,j):
        rays = V+[unit[i],unit[j]]
        M = [[dot(x,Qx(y)) for y in rays] for x in rays]
        try:
            nodes,d = check(M)
        except ArithmeticError as err:
            print("direct check incomplete:",(i,j),str(err),flush=True)
            break
        total += nodes
        maxdepth = max(maxdepth,d)
        print((i,j),nodes,d,flush=True)
else:
    print("ALL DIRECT CERTIFICATES:",total,maxdepth)
```
