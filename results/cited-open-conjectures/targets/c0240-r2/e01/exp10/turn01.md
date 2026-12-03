```python
from itertools import combinations
from functools import reduce, lru_cache
from operator import and_, or_
from collections import Counter

def search(m):
    l = m - 1
    B = (6,) + (1,) * l
    translates = [
        tuple(((1 << ((j+1) % 5)) | (1 << ((j+2) % 5))) if r == a else 1 << j
              for r in range(m))
        for a in range(m) for j in range(5)
    ]
    allowed = [[sum(1 << t for t, C in enumerate(translates) if C[r] & x == C[r])
                for x in range(32)] for r in range(m)]
    star = 1 << (4*m - 1)
    full = (1 << star) - 1
    free = [(r,j) for r in range(m) for j in range(5) if not B[r] >> j & 1]
    bitsets = []
    for h in range(len(free)):
        half = 1 << h
        v = ((1 << half) - 1) << half
        width = 2 * half
        while width < star:
            v |= v << width
            width *= 2
        bitsets.append(v)
    trsets = [reduce(and_, (v for (r,j),v in zip(free,bitsets) if C[r] >> j & 1), full)
              for C in translates]
    @lru_cache(maxsize=2048)
    def compatible(w):
        if not w:
            return 0
        b = w & -w
        return trsets[b.bit_length()-1] | compatible(w ^ b)

    def witness(rows):
        return reduce(and_, (allowed[r][x] for r,x in enumerate(rows)))
    def supersets(rows, within):
        return 1 << (5*m - sum((x | y).bit_count() for x,y in zip(rows,within)))

    for s in range(l//2 + 1):
        choices = list(combinations(range(1,m),s))
        stats, best, ties = Counter(), {}, Counter()
        for E in range(32):
            for Q in range(32):
                for P in (range(32) if s else [Q]):
                    if s and P == Q:
                        continue
                    seeds = [(E,) + tuple(P if i in I else Q for i in range(1,m))
                             for I in choices]
                    ws = [witness(S) for S in seeds]
                    stats["tested"] += 1
                    # Every pair can be permuted so its first seed is seeds[0].
                    if not all(ws[0] & w for w in ws):
                        continue
                    stats["pass"] += 1
                    if ws[0] & 1:  # every seed already contains the fixed B
                        stats["inside"] += 1
                        continue
                    common = bool(reduce(and_, ws))
                    key = "common translate" if common else "moving witnesses only"
                    retained = reduce(and_, (compatible(w) for w in ws), full).bit_count()
                    outside = 0
                    for k in range(1,len(seeds)+1):
                        for part in combinations(seeds,k):
                            U = tuple(map(lambda xs: reduce(or_,xs),zip(*part)))
                            outside += (-1)**(k-1) * (supersets(U,(0,)*m) - supersets(U,B))
                    total = retained + outside
                    stats[key] += 1
                    if key not in best or total > best[key][0]:
                        best[key] = (total,E,P,Q,retained,outside)
                        ties[key] = 1
                    elif total == best[key][0]:
                        ties[key] += 1
                    if total > star:
                        print("STRICT",m,s,E,P,Q,retained,outside,total,star,flush=True)
                        return True
        print("m,s,star",m,s,star,"stats",dict(stats),
              "best (total,E,P,Q,retained,outside)",best,"multiplicity",dict(ties),flush=True)
    return False

for m in (2,4):
    if search(m):
        break
```
