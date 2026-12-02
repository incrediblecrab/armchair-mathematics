```python
from collections import Counter
from itertools import chain
from math import isqrt
from sympy import factorint

def witness(t, w):
    m = t - 25*w*w
    stop = isqrt(m) + 1
    # At least one square has an odd root, necessarily ±1 modulo 5.
    for a in chain(range(1, stop, 10), range(9, stop, 10)):
        b = isqrt(m - a*a)
        if a*a + b*b != m:
            continue
        u = a if a % 5 == 1 else -a
        v = b if b % 5 == 1 else -b
        numerators = (u-1, v+5*w-1, v-5*w-1)
        assert all(h % 10 == 0 for h in numerators)
        x, y, z = (h//10 for h in numerators)
        n = x*(5*x+1) + y*(5*y+1)//2 + z*(5*z+1)//2
        assert 20*n + 2 == t
        return (u, v, w), (x, y, z)
    raise AssertionError(("two-square criterion gave no witness", t, w))

step = 1_067_220
assert step == 20*9*49*121
hist = Counter()
excluded = 0
gaps = []
best = -1
best_ks = []
for k in range(20, 4097):
    t = 22 + step*k
    if any(e > 1 for e in factorint(t).values()):
        excluded += 1
        continue
    limit = isqrt(t)//5
    blocked = []
    for w, q in enumerate((11, 3, 3, 7, 7)):
        m = t - 25*w*w
        assert m % q == 0 and m % (q*q) != 0
        blocked.append((q, 1))
    for w in range(5, limit+1):
        m = t - 25*w*w
        factors = factorint(m)
        obstruction = min(((q, e) for q, e in factors.items()
                           if q % 4 == 3 and e % 2), default=None)
        if obstruction is not None:
            blocked.append(obstruction)
            continue
        uvw, xyz = witness(t, w)
        assert len(blocked) == w
        hist[w] += 1
        if w > best:
            best, best_ks = w, []
            example = dict(k=k, n=(t-2)//20, t=t, limit=limit,
                           first_unblocked=w, residual=m, factors=factors,
                           uvw=uvw, xyz=xyz, prefix_obstructions=blocked)
        if w == best:
            best_ks.append(k)
        break
    else:
        assert len(blocked) == limit+1
        gaps.append(k)
        if len(gaps) == 1:
            print("COMPLETE CERTIFICATE (index is w, entry is (prime, valuation)):",
                  dict(k=k, n=(t-2)//20, t=t, limit=limit, table=blocked))

represented = sum(hist.values())
assert represented + excluded + len(gaps) == 4097-20
print("total, nonsquarefree, squarefree, directly verified P witnesses:",
      4097-20, excluded, represented+len(gaps), represented)
print("complete-cover k:", gaps)
print("first unblocked w -> number of squarefree targets:", sorted(hist.items()))
if represented:
    print("longest blocked prefix among represented targets:", best, "all k:", best_ks)
    print("first extremal example:", example)
```
