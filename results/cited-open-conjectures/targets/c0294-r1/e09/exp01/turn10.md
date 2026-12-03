```python
from itertools import combinations_with_replacement, product
from collections import Counter
from functools import lru_cache

W = (0, 1, 4, 11, 25, 35, 34)
# Enumerate the entire cost <40 domain, independently of the earlier
# no-|x|=4 certificate. Keep one representative under global arc reversal.
def generate(prefix, floor, left, total, budget):
    if left == 0:
        if total == 0 and prefix >= tuple(-x for x in reversed(prefix)):
            yield prefix
        return
    for x in range(floor, 7):
        rem = -total-x
        if W[abs(x)] <= budget and (left-1)*x <= rem <= 6*(left-1):
            yield from generate(prefix+(x,), x, left-1, total+x, budget-W[abs(x)])
allprof = list(generate((), -6, 15, 0, 39))
bucket = lambda x: max(-x[0],x[-1])
print("all score profiles modulo reversal, by max magnitude:",
      sorted(Counter(map(bucket,allprof)).items()))
print("Prop 2.5 threshold:", (15-3-2*3+2)//2, "for semidegree range = 2 max|x|")

# For a source component of size t after deleting 2 vertices, the total
# centered outdegree is at least 6t - internal_edges - edges_to_deleted.
cutmin = {}
for t in range(1,7):
    cutmin[t] = min(
        6*t - t*(t-1)//2 + sum(x*(x-1)//2 for x in a)
        - 2*t + sum(x*y for x,y in zip(a,z))
        for a in combinations_with_replacement(range(4),5) if sum(a)==t
        for z in product(*(range(min(2,3-x)+1) for x in a)) if sum(z)==2
    )
print("source cut: size -> required score sum:",cutmin)
for m in (3,4):
    # Reversal allowed when choosing a source rather than a sink.
    reps = [x for x in allprof if bucket(x)==m]
    oriented = {s for x in reps for s in (x,tuple(-v for v in reversed(x)))}
    tops = {t:max(sum(x[-t:]) for x in oriented) for t in range(1,8)}
    print("magnitude",m,"available top-t sums:",tops)
    print("possible small end SCC sizes (never size 2):",
          [t for t in (1,3,4,5,6) if tops[t]>=cutmin[t]])

    hall = Counter()
    for x in oriented:
        y = x[::-1]
        for h in (1,2,3):
            for q in range(9-h):
                if q and y[q-1]<6-(q+h-2):
                    continue
                if y[q+h-1]<6-(q+h-1):
                    continue
                if 2*sum(y[:q]) >= q*(15-q)-min(2*q,10)-2*q*(h-1):
                    hall[h,q] += 1
    print("Hall obstruction survivors:",sorted(hall.items()))

    # Which source/sink cuts of a minimum factor survive the scored
    # minority<=holes bound? Record occupancies, not just cut sizes.
    live = []
    for q in range(3,8):
        for a in combinations_with_replacement(range(4),5):
            if sum(a)!=q:
                continue
            holes = sum(v*(3-v) for v in a)
            if 2*tops[q] >= q*(15-q)-3*holes:
                live.append((q,a,holes,(q*(15-q)-3*holes+1)//2,tops[q]))
    print("surviving factor cuts (size, occupancies, holes, required, available):",
          live,flush=True)
```
