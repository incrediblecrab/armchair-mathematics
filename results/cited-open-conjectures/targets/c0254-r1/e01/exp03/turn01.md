```python
from itertools import product
from collections import Counter

# x is the midpoint on the strip edge; y=6 subdivides edge (0,3) of K3,3.
cap_edges = [(i,j) for i in range(3) for j in range(3,6) if (i,j)!=(0,3)]
cap_edges += [(0,6),(3,6),(6,7)]
cap = Counter()
for c in product(range(2), repeat=8):
    deg = [0]*8
    for u,v in cap_edges:
        if c[u] == c[v]:
            deg[u] += 1
            deg[v] += 1
    if max(deg[:7]) <= 1:
        cap[c[7],c[6],2*sum(c)-8,deg[7]] += 1
print("cap (x,y,added D,slot used at x by bridge): multiplicities", sorted(cap.items()))
assert set(cap) == {(0,1,0,0),(1,0,0,0)}

outer = [(i,(i+1)%5) for i in range(5)]
inner = [(5+i,5+(i+2)%5) for i in range(5)]
F = (0,2)
k = len(F)
h = 1 << k
n = h*h
local = outer + inner + [(i,5+i) for i in range(5) if i not in F]

# A boundary state is a_outer + h*b_inner, packed in the order F.
def make(mask):
    T = [[set() for _ in range(n)] for _ in range(n)]
    for c in product(range(2), repeat=10):
        w = 2*sum(c)-10
        busy = 0
        requests = []
        for u,v in local:
            e = (1<<u)|(1<<v)
            if (u,v) in mask:
                if c[u] != c[v]:
                    requests.append(e)  # midpoint must use one endpoint's slot
            elif c[u] == c[v]:
                if busy & e:
                    break
                busy |= e
        else:
            def match(i, used):
                if i == len(requests):
                    return True
                choices = requests[i] & ~used
                while choices:
                    bit = choices & -choices
                    if match(i+1, used|bit):
                        return True
                    choices -= bit
                return False
            a = sum(c[j]<<t for t,j in enumerate(F))
            b = sum(c[5+j]<<t for t,j in enumerate(F))
            for prev,nxt in product(range(h), repeat=2):
                cost = sum(1<<(5+j) for t,j in enumerate(F) if ((prev^b)>>t)&1 == 0)
                cost |= sum(1<<j for t,j in enumerate(F) if ((nxt^a)>>t)&1 == 0)
                if not (cost & busy) and match(0, busy|cost):
                    T[prev+h*b][a+h*nxt].add(w)
    return T

A,B = make(set(outer)),make(set(inner))
def powers(T,limit):
    I = [[{0} if x==y else set() for y in range(n)] for x in range(n)]
    out = [I]
    arcs = [[(j,w) for j,S in enumerate(row) for w in S] for row in T]
    for _ in range(limit):
        C = [[set() for _ in range(n)] for _ in range(n)]
        for x,row in enumerate(out[-1]):
            for y,S in enumerate(row):
                if S:
                    for z,w in arcs[y]:
                        C[x][z].update(d+w for d in S)
        out.append(C)
    return out

limit = 8
AP,BP = powers(A,limit),powers(B,limit)
def trace(P,Q):
    return {u+v for x in range(n) for y in range(n) for u in P[x][y] for v in Q[y][x]}
target = {-2,0,2}
print("weighted arcs A,B:", *(sum(len(S) for row in T for S in row) for T in (A,B)))
stats = Counter()
for r,s in product(range(1,limit+1),repeat=2):
    if (r+s)%2:
        D = trace(AP[r],BP[s])
        stats[tuple(sorted(D & target))] += 1
        if r+s <= 5 or not D & target:
            print("full trace", (r,s), sorted(D))
print("target intersections, positive lengths <=8 with odd sum:", sorted(stats.items()))

# An explicit 2-step, weight-0 closed walk can be inserted any number
# of times at the beginning of its run without changing either junction.
def pumps(T):
    return {x: next(( (y,w,-w) for y in range(n) for w in sorted(T[x][y])
                       if -w in T[y][x]), None) for x in range(n)}
pa,pb = pumps(A),pumps(B)
for r,s in [(1,2),(2,1)]:
    certificates = {}
    for x,y in product(range(n),repeat=2):
        if pa[x] is None or pb[y] is None:
            continue
        for u,v in product(sorted(AP[r][x][y]),sorted(BP[s][y][x])):
            if u+v in target:
                certificates.setdefault(u+v,(x,y,u,v,pa[x],pb[y]))
    print("base", (r,s), "D -> (A start,B start,A weight,B weight,A pump,B pump):",
          sorted(certificates.items()))
```
