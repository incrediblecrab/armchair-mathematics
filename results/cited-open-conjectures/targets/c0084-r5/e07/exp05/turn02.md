```python
import numpy as np
from itertools import product
from collections import Counter

A = np.array([1, 1, 1, -1, -1, -1])
I = np.arange(1, 7)
J = [0, 1, 3, 4]

def length(V):
    return sum(abs((V[..., j] - V[..., i]) // 6)
               for j in range(6) for i in range(j))

def rank_test(w):
    # For q=c+6s, r_v(p,q)=sum_i max(B_i-s,0),
    # B_i=floor((v_i-6*[i>p]-c)/6)+1. For integral B, domination
    # for every integer s is equivalent to domination of every sum
    # of the j largest B_i (take s at the j-th largest entry).
    checks = []
    for p in (6, 3, 1, 2, 4, 5):
        for c in range(1, 7):
            shift = 6*(I > p) + c
            top = np.sort((w-shift)//6 + 1)[::-1].cumsum()
            checks.append((shift, top))
    def below(V):
        ids = np.arange(len(V))
        for shift, top in checks:
            if not len(ids):
                break
            b = (V[ids]-shift)//6 + 1
            sums = np.sort(b, axis=1)[:, ::-1].cumsum(axis=1)
            ids = ids[np.all(sums <= top, axis=1)]
        ok = np.zeros(len(V), dtype=bool)
        ok[ids] = True
        return ok
    return below

hist, target, total = Counter(), Counter(), 0
best = None
for h, m in product(range(-3, 4), range(3, 7)):
    w = np.array([3+6*m, 8, 7, 11, -12, 4-6*m]) + 6*h*A
    L = int(length(w))
    below = rank_test(w)
    labels = [(a, a+d) for a in range(1, 7) for d in range(1, 2*L+1) if d % 6]
    a, b = np.array(labels).T[:, :, None]
    def swaps(v):
        return v + (b-a)*((v%6 == a%6).astype(int) - (v%6 == b%6))
    assert below(swaps(w)).sum() == L
    for k, r in product(range(4), repeat=2):
        x = np.array([3, 2, 1-6*r, 6+6*r, 5, 4]) + 6*k*A
        if not below(x[None, :])[0]:
            continue
        total += 1
        P = swaps(x)
        ok = below(P)
        dx = int(ok.sum())
        lx = int(length(x))
        down = length(P) < lx
        assert np.count_nonzero(ok & down) == lx
        qx = dx-L
        hist[qx] += 1
        j = labels.index((2, 5))
        y = P[j]
        assert length(y) > lx
        assert [i+1 for i in J if y[i] < y[i+1]] == [1, 5]
        dy = int(below(swaps(y)).sum()) if ok[j] else None
        target["outside" if dy is None else "positive" if dy > L else "zero"] += 1
        key = (qx, L-lx, L, k, r, h, m)
        if best is None or key < best[0]:
            ups = [labels[i] for i in np.flatnonzero(ok & ~down)]
            best = (key, dict(k=k,r=r,h=h,m=m,x=x.tolist(),w=w.tolist(),
                              lx=lx,L=L,dx=dx,y=y.tolist(),dy=dy,
                              up_labels=ups, degree_by_a=np.bincount(
                                  a.ravel()[ok], minlength=7)[1:].tolist()))
print("rank-test comparable:", total, "base defect histogram:", sorted(hist.items()))
print("distinguished swap at comparable bases:", dict(target))
print("smallest base defect, then shortest interval:", best[1])
```
