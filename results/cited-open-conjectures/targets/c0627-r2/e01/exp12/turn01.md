```python
from collections import Counter
from functools import lru_cache, reduce
from itertools import product
from math import gcd
from operator import or_

def scan(q, r, all_diagonals=True):
    # F[i,i]=d[i], F[i,i-1]=b[i], with b[0]=0.
    H = r*(q-1)
    units = tuple(d for d in range(q) if gcd(d, q) == 1)
    D = units if all_diagonals else (1,)
    hits = Counter()
    unresolved = []
    example = {}
    choices = tuple((a, b) for a, b in product(range(2), repeat=2))

    @lru_cache(None)
    def shifts(d, b, a, beta):
        c = a + beta*(d+b)
        return tuple(tuple(y + (-c-d*y-b*p) % q for p in range(q))
                     for y in range(q))

    @lru_cache(maxsize=16384)
    def states(rows, a, beta):
        # Bit L in entry p means length L is attainable ending with y_i=p.
        if not rows:
            return (1 << (a+beta),) + (0,)*(q-1)
        prev = states(rows[:-1], a, beta)
        d, b = rows[-1]
        return tuple(reduce(or_, (v << s for v, s in zip(prev, ss)), 0)
                     for ss in shifts(d, b, a, beta))

    options = tuple(product(D, range(q)))
    for d0 in D:
        for tail in product(options, repeat=r-1):
            rows = ((d0, 0),) + tail
            for a, beta in choices:
                spectrum = reduce(or_, states(rows, a, beta))
                # Both the empty and the entire short atom sum to zero for every h.
                for short in (0, r-2):
                    if (spectrum >> (H-short)) & 1:
                        tag = (a, beta, short)
                        hits[tag] += 1
                        example.setdefault(tag, rows)
                        break
                else:
                    continue
                break
            else:
                hits["needs_h"] += 1
                if len(unresolved) < 4:
                    unresolved.append(rows)
    assert sum(hits.values()) == len(D)**r * q**(r-1)
    print("q,r,diagonals =", (q,r,D), "F tested =", sum(hits.values()),
          "first hit (I mark,F mark,short length) =", dict(hits),
          "unresolved examples =", unresolved, flush=True)
    if (q,r) == (4,5):
        print("first F per successful branch, as (d_i,b_i) rows:", example, flush=True)
    states.cache_clear()
    shifts.cache_clear()

for q,r in ((3,4),(3,5),(4,4),(4,5),(4,6),(5,4)):
    scan(q,r)
for q,r in ((5,7),(8,5),(9,5),(16,4)):
    scan(q,r,False)
```
