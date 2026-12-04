```python
from itertools import permutations, product, combinations, islice
from math import comb, factorial
import numpy as np

def endpoints(w):
    # One column per word. row and col store maxima over strictly inner endpoints.
    n, m = w.shape
    col = np.ones((n, m), dtype=np.uint8)
    fm = np.ones(m, dtype=np.uint8)
    for i in range(n - 2, -1, -1):
        row = np.ones(m, dtype=np.uint8)
        for j in range(i + 1, n):
            d = np.abs(w[i] - w[j])
            ok = (d < 4) | (d > 7)
            f = (col[j] + 1) * ok
            r = (row + 1) * ok
            np.maximum(row, f, out=row)
            np.maximum(col[j], r, out=col[j])
        np.maximum(fm, row, out=fm)
    return fm, col.max(axis=0)

# All orders with one run per residue. Translation fixes first=0; negation
# fixes the sign of the second residue without changing any edge color.
hist = np.zeros(12, dtype=np.int64)
best = 12
for second in range(1, 6):
    it = permutations(x for x in range(1, 11) if x != second)
    while chunk := list(islice(it, 8192)):
        w = np.empty((11, len(chunk)), dtype=np.int8)
        w[0], w[1], w[2:] = 0, second, np.array(chunk, dtype=np.int8).T
        f, r = endpoints(w)
        score = np.maximum(f, r)
        hist += np.bincount(score, minlength=12)
        j = int(score.argmin())
        if int(score[j]) < best:
            best, example = int(score[j]), w[:,j].tolist()
assert hist.sum() == factorial(10)//2
print("one-run quotient, orbit histogram", {i:int(x) for i,x in enumerate(hist) if x},
      "minimizer", example, flush=True)

for a, t in [(54,12), (23,5), (45,10), (67,15), (89,20)]:
    n = 11*t
    print("a,n,blue,peel,slack:", a,n,22*t*t,comb(n-a+2,2),
          22*t*t-comb(n-a+2,2))
# Exact small certificate for arbitrary orders with a common block divisor.
# This tests even unequal splits, provided EVERY run is divisible by g.
# Blue edges in the word of whole g-blocks depend only on site totals.
for a,t in [(54,12),(67,15),(89,20)]:
    for g in range(2,t+1):
        if t % g: continue
        q = t//g
        k = (a+g-1)//g
        print("common divisor", (a,t,g), "compressed n,target,m,required",
              (11*q,k,22*q*q,comb(11*q-k+2,2)), flush=True)

def packets(shape):
    groups = []
    first = 0
    for size in shape:
        groups.append(tuple(permutations(range(first, first+size))))
        first += size
    return np.asarray([sum(p, ()) for p in product(*groups)], dtype=np.int8).T.copy()

def expand(p, shape, reps, weight):
    out = []
    start = 0
    for size, times, wt in zip(shape, reps, weight):
        # Repeat this packet's cyclic list, inflating each occurrence to wt.
        out.append(np.tile(np.repeat(p[start:start+size], wt, axis=0), (times,1)))
        start += size
    return np.concatenate(out, axis=0)

def definition(w, a):
    order = [h//2 if not h%2 else a-1-h//2 for h in range(a)]
    return any(all(not 4 <= abs(w[s[x]]-w[s[y]]) <= 7
                   for x,y in zip(path,path[1:]))
               for s in combinations(range(len(w)),a)
               for path in (order,order[::-1] if a == 2 else [a-1-x for x in order]))
assert definition(example,best) and not definition(example,best+1)

# Census all cycle orders within each consecutive red-clique packet.
# At (54,3) compare two/three runs per site with vertex-by-vertex mixing.
# At (67,3) add three-run and fully interleaved orders on the tight ray.
for shape in ((4,3,4),(3,4,4)):
    p = packets(shape)
    for a,t,reps in [(54,12,(2,2,2)),(54,12,(3,3,3)),(54,12,(12,12,12)),
                     (54,12,(12,1,12)),(67,15,(3,3,3)),(67,15,(15,15,15)),
                     (67,15,(15,1,15))]:
        w = expand(p, shape, reps, [t//v for v in reps])
        f,r = endpoints(w)
        sc = np.maximum(f,r)
        j = int(sc.argmin())
        print("packets",shape,"target",a,"period counts",reps,"orders",len(sc),
              "min/max",int(sc[j]),int(sc.max()),"number at min",int((sc==sc[j]).sum()),
              "best cycles",p[:,j].tolist(),"F,R",int(f[j]),int(r[j]),flush=True)
        if sc[j] < a:
            print("CANDIDATE expanded word:", w[:,j].tolist(), flush=True)
```
