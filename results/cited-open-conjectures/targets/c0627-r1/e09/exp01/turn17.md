```python
from collections import defaultdict
from itertools import combinations
from math import comb, factorial, prod
import networkx as nx

# Count distinct threshold matrices M, not just (support,B). On an
# occupied cell write M=4B+3-e. If B=0, e=3 would make it unoccupied.
choose_support = comb(25, 18)
dp = {(0, 0): 1}
for _ in range(18):
    nxt = defaultdict(int)
    for (b, deficit), count in dp.items():
        for B in range(4):
            for e in range(3 + int(B > 0)):
                if b+B <= 35 and deficit+e <= 8:
                    nxt[b+B, deficit+e] += count
    dp = nxt

for b in (34, 35):
    d = 2*b - 66
    by_h = {h: choose_support*comb(18,h)*comb(18,b-2*h)
            for h in range(19) if 0 <= b-2*h <= 18}
    all_shapes = sum(by_h.values())
    all_M = choose_support*dp[b, 2*d]
    shapes_check = matrices_check = 0
    for n3 in range(19):
        for n2 in range(19-n3):
            n1 = b-3*n3-2*n2
            n0 = 18-n3-n2-n1
            if min(n0,n1) < 0:
                continue
            weight = choose_support*factorial(18)//prod(factorial(i) for i in (n0,n1,n2,n3))
            shapes_check += weight
            # Inclusion-exclusion for e_1+...+e_18=2d, with e_i<=2
            # on n0 cells and <=3 on the others.
            ways = sum((-1)**(i+j)*comb(n0,i)*comb(18-n0,j)*comb(2*d-3*i-4*j+17,17)
                       for i in range(n0+1) for j in range(19-n0)
                       if 3*i+4*j <= 2*d)
            matrices_check += weight*ways
    assert (all_shapes,all_M) == (shapes_check,matrices_check)
    print(f"b={b}: h={min(by_h)}..{max(by_h)}; labeled (support,B)={all_shapes}; "
          f"maximal-decrement (support,B,D)={all_shapes*comb(18,d)}; "
          f"distinct length-186 matrices M={all_M}")

# Exhibit a positive indexed certificate on the first of the 616 final
# H representatives. This one Y will work at both b=34 and b=35,
# for all allowed decrements and all cellwise +8 twists.
A = ((0,0,0),(0,1,1),(1,0,1),(1,1,0),(1,1,1))
H = [i for i in range(25) if (3151414 >> i) & 1]
outside = [i for i in range(25) if i not in H]
Q = set(H[:7] + outside[:9])
S = set(H) | Q
assert len(H)==9 and len(Q)==16 and len(S)==18
cap = [4*int(i in H) + 2*int(i in Q) for i in range(25)]

def compositions(n, k):
    if k == 1:
        yield (n,)
    else:
        for i in range(n+1):
            for tail in compositions(n-i,k-1):
                yield (i,)+tail

margins = []
for t in range(8):
    a = tuple(t*v % 8 for v in (-1,1,1,1,-2))
    n, rem = divmod(48-sum(a),8)
    if n >= 0 and not rem:
        margins.extend(tuple(x+8*y for x,y in zip(a,p)) for p in compositions(n,5))
assert len(set(margins))==len(margins)==595
rows = [sum(cap[5*i:5*i+5]) for i in range(5)]
cols = [sum(cap[j::5]) for j in range(5)]

def witness():
    G = nx.DiGraph()
    for i in S:
        G.add_edge(i//5,5+i%5,capacity=cap[i])
    for r in margins:
        if any(x>y for x,y in zip(r,rows)):
            continue
        for i,n in enumerate(r):
            G.add_edge(10,i,capacity=n)
        for c in margins:
            if any(x>y for x,y in zip(c,cols)):
                continue
            for j,n in enumerate(c):
                G.add_edge(5+j,11,capacity=n)
            value,f = nx.maximum_flow(G,10,11,flow_func=nx.algorithms.flow.edmonds_karp)
            if value==48:
                return [f.get(i//5,{}).get(5+i%5,0) for i in range(25)]
    raise AssertionError("strong core unexpectedly missed")

Y = witness()
X = [2*y for y in Y]
coords = [A[i//5]+A[i%5] for i in range(25)]
sums = tuple(sum(x*g[k] for x,g in zip(X,coords)) for k in range(6))
assert sum(X)==96 and all(z%16==0 for z in sums) and all(0<=y<=v for y,v in zip(Y,cap))
print("Explicit example: H =",H,"Q34 =",sorted(Q),"Q35 adds cell",H[7])
print("X rows:",[X[i:i+5] for i in range(0,25,5)],"integer coordinate sums:",sums)
for b in (34,35):
    Qb = Q if b==34 else Q|{H[7]}
    B = [2*int(i in H)+int(i in Qb) for i in range(25)]
    assert sum(B)==b
    best = None
    for D in combinations(sorted(S),2*b-66):
        M = [(4*B[i]+3-2*int(i in D)) if i in S else 0 for i in range(25)]
        assert sum(M)==186 and all(x<=m for x,m in zip(X,M))
        weight = prod(comb(m,x) for m,x in zip(M,X))
        if best is None or weight<best[0]:
            best=(weight,D)
    print(f"b={b}: minimum indexed subtotal of this X over maximal D = {best[0]}, "
          f"attained at D={best[1]}")
```
