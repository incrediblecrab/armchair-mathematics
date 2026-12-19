```python
from itertools import permutations, product, combinations
from collections import Counter
import numpy as np

perms = list(permutations(range(5)))
def blue(x, y):
    return (x-y) % 5 in (0, 1, 4)

# Only rename C5 types; do not identify an order with its reflection.
def canonical(p):
    return min(tuple((s*(v-p[0])) % 5 for v in p) for s in (-1, 1))
first = sorted({canonical(p) for p in perms})
assert len(first) == 12

def score(words):
    w = np.asarray(words, dtype=np.int16).T.copy()
    n, b = w.shape
    L = np.ones((n,b), dtype=np.int16)
    R = L.copy()
    best = L[-1].copy()
    for gap in range(1,n):
        diff = abs(w[gap:] - w[:-gap])
        ok = (diff <= 1) | (diff == 4)
        L, R = (np.maximum(L[:-1], np.where(ok, 1+R[1:], 0)),
                np.maximum(R[1:], np.where(ok, 1+L[:-1], 0)))
        best = np.maximum(best, L[-1])
    return best

def direct(w):
    for size in range(len(w), 1, -1):
        for sub in combinations(w, size):
            path = [sub[i//2 if i%2 == 0 else -(i//2)-1] for i in range(size)]
            if all(blue(x,y) for x,y in zip(path,path[1:])):
                return size
    return 1

for w in (perms[17], perms[0]+perms[54], perms[31]+perms[27]):
    assert score([w])[0] == direct(w)

def survey(widths):
    hist = Counter()
    best, example = 10**4, None
    batch, orders = [], []
    def flush():
        nonlocal best, example
        a = score(batch)
        hist.update(map(int,a))
        j = int(np.argmin(a))
        if a[j] < best:
            best, example = int(a[j]), orders[j]
        batch.clear()
        orders.clear()
    for p in product(first, *([perms]*(len(widths)-1))):
        batch.append(tuple(x for order,h in zip(p,widths) for x in order for _ in range(h)))
        orders.append(p)
        if len(batch) == 1024:
            flush()
    if batch:
        flush()
    print("widths", widths, "orders",sum(hist.values()), "P histogram",sorted(hist.items()),
          "minimizer",example, flush=True)

for widths in [(1,), (1,1), (1,2), (2,1), (2,2), (1,1,1)]:
    survey(widths)

# Exact cross-layer certificates: take p low vertices in increasing order
# in A and p high vertices in decreasing order in B. End at a high
# vertex compatible with a prescribed first type c of any interior AP.
# Such a shell can be prefixed without reflecting that interior AP.
def shells(A,B):
    best = [0]*5
    for m in range(1,6):
        for lo in combinations(A,m):
            for hi in combinations(B[::-1],m):
                if (all(blue(x,y) for x,y in zip(lo,hi))
                    and all(blue(x,y) for x,y in zip(hi,lo[1:]))):
                    for c in range(5):
                        if blue(hi[-1],c):
                            best[c] = m
    return best

shell_hist = Counter()
for A,B in product(first,perms):
    s = shells(A,B)
    shell_hist[min(s),max(s)] += 1
print("shell histogram (worst prescribed first type, best first type), in pairs:",
      sorted(shell_hist.items()))
```
