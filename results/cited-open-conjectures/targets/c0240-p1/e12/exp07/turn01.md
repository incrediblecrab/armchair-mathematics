```python
from itertools import permutations, product, combinations_with_replacement
from collections import Counter

def submasks_with_maximal_support(row, parity):
    if row.bit_count() % 2 == parity:
        return [row]
    return [row ^ (1 << j) for j in range(row.bit_length()) if row >> j & 1]

for q in (7, 11):
    n = 3*q
    rows = [((1 << q)-1) << (h*q) for h in range(3)]
    def translate(d, a, b):
        return sum(1 << (((x//q+b)%3)*q + (x%q+a)%q)
                   for x in range(n) if d >> x & 1)
    stats, hist, exceptions = Counter(), Counter(), []
    for f, g, u, v, s in permutations(range(5)):
        if f > g:
            continue
        for h in range(3):
            pts = [(f,i) for i in range(3)] + [(g,i) for i in range(3)]
            pts += [(u,0),(u,1),(v,1),(v,2),(s,h)]
            d = sum(1 << (i*q+x) for x,i in pts)
            blocks = [translate(d,a,b) for a in range(q) for b in range(3)]
            vert = blocks[:3]
            offsets = [[0]+[1 << j for j in range(n) if not (di >> j & 1)]
                       for di in vert]
            bad = 0
            stats["blocks"] += 1
            stats["packets"] += sum(8*len(z) for z in offsets)
            for i,j in combinations_with_replacement(range(3),2):
                m = vert[i] | vert[j]
                # In each row the two supports share both full-fiber points.
                # Thus U_i + U_j is exactly the row-even space on m.
                assert all((vert[i] & vert[j] & row).bit_count() >= 2 for row in rows)
                es = {(a^b) & ~m for a in offsets[i] for b in offsets[j]}
                # Same total row parities and E=0 implies the packets intersect.
                es.remove(0)
                tops = {}
                for p in range(8):
                    choices = [submasks_with_maximal_support(m & row, (p>>k)&1)
                               for k,row in enumerate(rows)]
                    tops[p] = sorted((a|b|c for a,b,c in product(*choices)),
                                     key=int.bit_count, reverse=True)
                for e in es:
                    stats["disjoint_equal_color_types"] += 1
                    p = sum(((e & row).bit_count()%2) << k for k,row in enumerate(rows))
                    capable = [t for t in blocks if not e & ~t]
                    if all(any(not x & ~t for t in capable) for x in tops[p]):
                        bad += 1
                        if len(exceptions) < 3:
                            exceptions.append(((f,g,u,v,s,h),i,j,e))
            hist[bad] += 1
    print("q",q,"counts",dict(stats),"histogram of compatible disjoint equal-color types",
          sorted(hist.items()),"first exceptions",exceptions,flush=True)
```
