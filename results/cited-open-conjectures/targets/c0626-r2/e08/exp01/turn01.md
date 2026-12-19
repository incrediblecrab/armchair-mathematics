```python
from itertools import product, combinations_with_replacement
from collections import Counter
import numpy as np

# Canonical ordered placements under AGL(2,5): translate site 0 to zero;
# send the first nonzero difference to e1, the first one off its line to e2.
placements, ranks = [], []
def extend(p, d):
    if len(p) == 6:
        placements.append(p)
        ranks.append(d)
        return
    if d == 0:
        choices = [((0,0),0), ((1,0),1)]
    elif d == 1:
        choices = [((x,0),1) for x in range(5)] + [((0,1),2)]
    else:
        choices = [(v,2) for v in product(range(5), repeat=2)]
    for v, e in choices:
        extend(p + (v,), e)

extend(((0,0),), 0)
P = np.array(placements, dtype=np.int16)
ranks = np.array(ranks)
print("canonical ordered placements by affine rank:", Counter(ranks.tolist()))
assert sum(int((ranks == d).sum()) * (1,24,480)[d] for d in range(3)) == 25**5

profiles = [c for c in combinations_with_replacement(range(1,5), 6) if sum(c)==18]
bits = np.left_shift(np.uint32(1), np.arange(25, dtype=np.uint32))
full = (1<<25)-1
for c in profiles:
    coeff = np.array([a for a in product(*(range(v+1) for v in c)) if sum(a)==10],
                     dtype=np.int16).T.copy()
    misses = Counter()
    exceptional = Counter()
    witness = None
    for start in range(0,len(P),256):
        B = P[start:start+256]
        x = (B[:,:,0] @ coeff) % 5
        y = (B[:,:,1] @ coeff) % 5
        masks = np.bitwise_or.reduce(bits[5*x+y], axis=1)
        for j, mask in enumerate(masks.tolist()):
            d = int(ranks[start+j])
            h = 25-mask.bit_count()
            misses[d,h] += 1
            if d != 2 or not h:
                continue
            p = placements[start+j]
            mass = Counter()
            for v,w in zip(p,c):
                mass[v] += w
            largest_line = max(
                max(sum(w for (x,y),w in mass.items() if (a*x+b*y)%5 == t)
                    for t in range(5))
                for a,b in [(1,0)]+[(s,1) for s in range(5)])
            off_line = 18-largest_line
            off_point = 18-max(mass.values())
            exceptional[off_line,off_point] += 1
            if witness is None or (off_line,off_point,h) > witness[:3]:
                witness = (off_line,off_point,h,p,
                           [divmod(t,5) for t in range(25) if not (mask>>t)&1])
    print("capacities",c,"count vectors",coeff.shape[1],
          "histogram (rank,holes):",sorted(misses.items()))
    print("rank-two failures (min outside line,min outside point):",
          sorted(exceptional.items()),"extreme example:",witness,flush=True)
```
