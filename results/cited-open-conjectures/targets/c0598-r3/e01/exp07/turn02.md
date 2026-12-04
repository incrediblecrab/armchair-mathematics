```python
from itertools import combinations
from functools import lru_cache
from time import monotonic
from collections import Counter

class Budget(Exception):
    pass

@lru_cache(None)
def options(col, q):
    return tuple((x, tuple(int(x != y) for y in col))
                 for x in range(min(q, max(col) + 2)))

def path_search(d, q, mask, k, limit):
    # Columns are restricted-growth strings, sorted within the histogram.
    E = {j for j in range(1, d+1) if mask >> (j-1) & 1}
    F = set(range(1, d+1)) - E
    if not E or not F:
        return None
    good = [[[any(v <= t <= v+r for t in S) for v in range(d+1)]
             for r in range(d+1)] for S in (F,E)]
    work = 0

    def extend(cols):
        n = len(cols[0])
        if n == k:
            return tuple(zip(*cols))
        acc = [0]*n
        dest = [0]*d
        flags = [good[0]]*(n-1) + [good[1]]

        def fill(i):
            nonlocal work
            work += 1
            if work > limit:
                raise Budget
            if i == d:
                return extend(tuple(col+(x,) for col,x in zip(cols,dest)))
            lower = dest[i-1] if i and cols[i] == cols[i-1] else 0
            rem = d-i-1
            for x, delta in options(cols[i],q):
                if x < lower or not all(flags[j][rem][a+b]
                                        for j,(a,b) in enumerate(zip(acc,delta))):
                    continue
                dest[i] = x
                for j,b in enumerate(delta):
                    acc[j] += b
                ans = fill(i+1)
                if ans is not None:
                    return ans
                for j,b in enumerate(delta):
                    acc[j] -= b
            return None
        return fill(0)
    return extend(((0,),)*d)

def signature(rows, weights):
    e = f = 0
    for i,j in combinations(range(len(rows)),2):
        h = sum(w for w,x,y in zip(weights,rows[i],rows[j]) if x != y)
        assert h > 0
        if j == i+1:
            e |= 1 << (h-1)
        else:
            f |= 1 << (h-1)
    return e,f

def weights(n, total):
    for cuts in combinations(range(1,total),n-1):
        a = (0,)+cuts+(total,)
        yield tuple(y-x for x,y in zip(a,a[1:]))

def experiment(k, maxd, budget, deadline):
    # Each stored signature proves a path for EVERY mask containing e and avoiding f.
    # Replicating coordinates and padding constant coordinates gives further witnesses.
    cert = {}
    examples = 0
    for d in range(1,maxd+1):
        free, unknown, yes = {}, {}, Counter()
        for mask in range(1,1<<d):
            for q in range(3,k+1):
                if any(a <= q and t <= d and mask&e == e and not(mask&f)
                       for (e,f),(a,t) in cert.items()):
                    yes[q] += 1
                    continue
                if monotonic() > deadline:
                    print("partial stop",k,d,mask,q,flush=True)
                    return
                try:
                    rows = path_search(d,q,mask,k,budget)
                except Budget:
                    unknown.setdefault(q,[]).append(mask)
                    continue
                if rows is None:
                    free.setdefault(q,[]).append(mask)
                    continue
                e,f = signature(rows,(1,)*d)
                assert mask&e == e and not(mask&f)
                if k in (6,8) and q == 3 and mask == 1<<(d-1) and examples < 3:
                    print("example",k,d,q,mask,["".join(map(str,v)) for v in rows],
                          "edge/nonedge masks",e,f,flush=True)
                    examples += 1
                for t in range(d,maxd+1):
                    for w in weights(d,t):
                        ee,ff = signature(rows,w)
                        if ee&ff:
                            continue
                        # Keeping just one valid realization is sufficient for pruning.
                        if (q,t) < cert.get((ee,ff),(999,999)):
                            cert[ee,ff] = (q,t)
                yes[q] += 1
        print("k,d",k,d,"path counts",dict(sorted(yes.items())),
              "exhaustively path-free (masks)",free,
              "budget-unknown",unknown,flush=True)

start = monotonic()
for k,maxd,secs in [(6,7,85),(5,6,40),(7,6,65),(8,6,65)]:
    experiment(k,maxd,90000,min(monotonic()+secs,start+270))
    print("elapsed", round(monotonic()-start,2),flush=True)
```
