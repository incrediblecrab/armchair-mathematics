```python
from itertools import product, combinations_with_replacement
from math import comb

# Small-deficit certificate. Delete complement-isolated cells: this changes
# neither D nor n - omega(G[N(u) intersect N(v)]) for any missing edge uv.
# Every remaining cell has size <= m, since it is excluded from that common
# neighborhood for an incident repair. Keep m fixed and relax s >= 4 after
# deletion, so the enumeration is an upper bound even with universal vertices.
Q = 8
count = [0]*(Q+1)
best = [(-1, None) for _ in range(Q+1)]
types = list(product(range(Q+1), repeat=2))
for pairs in combinations_with_replacement(types, 4):
    double = [(a,b) for a,b in pairs if a and b]
    U = sum(min(a,b) for a,b in double)
    H = max((max(a,b) for a,b in double), default=0)
    if U+H > Q:
        continue
    A = sum(a for a,b in pairs)
    B = sum(b for a,b in pairs)
    D0 = sum(a*b for a,b in pairs)
    must_x = any(a and not b for a,b in pairs)
    must_y = any(b and not a for a,b in pairs)
    bmax = max((b for a,b in pairs if a), default=0)
    amax = max((a for a,b in pairs if b), default=0)
    for x in range(int(must_x), (max(0,Q-A) if A else 0)+1):
        for y in range(int(must_y), (max(0,Q-B) if B else 0)+1):
            D = x*A+y*B+D0
            if not D:
                continue
            need = max(x+A+min(B,y+bmax) if x*A else 0,
                       y+B+min(A,x+amax) if y*B else 0,
                       x+y+U+H if double else 0)
            for m in range(max(3,need), Q+1):
                count[m] += 1
                if D > best[m][0]:
                    best[m] = D, (x,y,pairs)
print("m | reduced templates passing common-clique test | max D |"
      " minimum conjectured missing edges over allowed k | maximizer")
for m in range(3,Q+1):
    sats = [m//2]
    if m >= 4:
        sats.append((m+3)//2 if m%2 else m//2)
    if m >= 5:
        sats.append((5*m+1)//6)
    print(m, count[m], best[m][0], comb(m,2)-max(sats), best[m][1], sep=" | ")
```
