```python
from itertools import product, accumulate
from collections import Counter

# 66 colors: five copies of each mask M_j, and one empty-mask color.
n = 13
M = [{2*(j+t) % n for t in range(6)} for j in range(n)]
assert all(all((v+1) % n not in m for v in m) for m in M)
assert all(5 * sum(v in m for m in M) == 30 for v in range(n))

def witness(r, empty):
    T = 30 - empty
    edges = []
    # Prefix variables P[t+13] = P[t] + T; enforce P[b]-P[a] <= c.
    def upper(a, b, c):
        edges.append((a % n, b % n, c - (b//n - a//n)*T))
    for j in range(n):
        upper(j, j+1, 5)
        upper(j+1, j, 0)
    for q in range(n):
        s = r[2*q % n]
        upper(q-5, q+1, 6*(6-s))
        upper(q+1, q-5, -6*(5-s))
    p = [0]*n
    for _ in range(n):
        changed = False
        for a,b,c in edges:
            if p[b] > p[a]+c:
                p[b] = p[a]+c
                changed = True
        if not changed:
            break
    else:
        return None
    x = tuple(p[(j+1) % n] + (T if j==12 else 0) - p[j] for j in range(n))
    assert min(x) >= 0 and max(x) <= 5 and sum(x)+empty == 30
    for v,s in enumerate(r):
        z = sum(x[j] for j in range(n) if v in M[j])
        assert 6*(5-s) <= z <= 6*(6-s)
    return x

hist = Counter()
for signs in product((-1,1), repeat=n):
    d0 = (13-sum(signs))//2
    d = tuple(accumulate(signs, initial=d0))
    if d0 % 2 or min(d)<1 or max(d)>12:
        continue
    r = tuple((v if i%2==0 else 13-v)//2 for i,v in enumerate(d[:-1]))
    feasible = tuple(e for e in (0,1) if witness(r,e) is not None)
    hist[feasible] += 1
    if not feasible and hist[feasible] == 1:
        print("first sequence without integral scale-six witness:", d[:-1])
print("exact histogram by feasible empty-color choices:", sorted(hist.items()))
print("labeled hub sequences:", sum(hist.values()))
print("ordered pairs certified at (66:30):", (sum(hist.values())-hist[()])**2)
```
