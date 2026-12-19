```python
from collections import Counter, defaultdict
from itertools import combinations

def lr(A, B, C):
    # State: cumulative letter counts u and the previous row's letter counts h.
    assert len(A) == len(B) == len(C) and sum(A) + sum(B) == sum(C)
    states = {((), ()): 1}
    for i, size in enumerate(c - a for a, c in zip(A, C)):
        nxt = defaultdict(int)
        for (u, h), mult in states.items():
            old = u + (0,)
            # Reading this row right-to-left, all j's precede all (j-1)'s.
            hi = [min(B[j] - old[j], old[j-1] - old[j] if j else size)
                  for j in range(i+1)]
            suffix = [0] * (i+2)
            for j in range(i, -1, -1):
                suffix[j] = suffix[j+1] + hi[j]
            # Lower-row letters <= j must end before upper-row letters >= j.
            cap = [A[i-1] - A[i] if i else size]
            for x in h:
                cap.append(cap[-1] + x)
            row = [0] * (i+1)
            def fill(j, used):
                if j == i+1:
                    hh = tuple(row)
                    uu = tuple(a+b for a, b in zip(old, hh))
                    nxt[uu, hh] += mult
                    return
                lo = max(0, size-used-suffix[j+1])
                top = min(hi[j], size-used, cap[j]-used)
                for x in range(lo, top+1):
                    row[j] = x
                    fill(j+1, used+x)
            fill(0, 0)
        states = nxt
    return sum(states.values())

def seed(drops, t, m):
    A = tuple(t * sum(j >= i for j in drops) for i in range(5))
    B = (2*t, t, t, t, 0)
    C = tuple(a+x for a,x in zip(A, (2*t-m, t, t, t, m)))
    return A, B, C

def F(drops, t, m, p, q):
    return lr(*(tuple(p*x for x in part for _ in range(q))
                for part in seed(drops, t, m)))

for m, k in [(1,3), (2,2)]:
    for drops in combinations(range(4), k):
        groups = defaultdict(list)
        for t in range(m, 3*m+2):
            values = tuple(F(drops,t,m,1,q) for q in (1,2,3))
            groups[values].append(t)
        print("m", m, "drop positions (1-based)", tuple(j+1 for j in drops),
              "H(1:3) -> t", dict(groups), flush=True)

axes = [(1,1),(2,1),(1,2),(2,2),(2,3),(3,2)]
print("paired axes", axes)
for t in range(1,5):
    print("paired t", t, [F((1,3),t,1,p,q) for p,q in axes], flush=True)
```
