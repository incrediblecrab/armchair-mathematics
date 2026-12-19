```python
from functools import cache
from itertools import permutations, product, groupby
from collections import Counter
import numpy as np

# Colors 1..4. A mark inserts one degree-three guard in each face
# of the rim edge. A rainbow face extends by its missing color,
# satisfying its guard and all three corners.
V = list(permutations(range(1, 5), 3))
U = (1, 2, 3)
I = np.broadcast_to(np.eye(16, dtype=np.uint8), (24,16,16))
def mul(a,b):
    return np.minimum(a @ b, 1)  # 0/1 entries, inner dimension 16
def power(a,n):
    r = I
    while n:
        if n & 1:
            r = mul(r,a)
        n //= 2
        if n:
            a = mul(a,a)
    return r
def hubs(j,v):
    return {U[j//2], v[((j-1)//2)%3]}

@cache
def step(j, junction, left_mark, right_mark, require_bare):
    m = np.zeros_like(I)
    for k,v in enumerate(V):
        h = hubs(j,v)
        if junction:
            # At either end of P0 the V2 spoke is retained.
            seen = h | hubs((j-1)%6,v)
        elif j == 0:
            seen = {U[0]}
        else:
            seen = h
        for a,b,c in product(range(1,5), repeat=3):
            if right_mark and (b == c or b in h or c in h):
                continue
            if (require_bare or not (left_mark or right_mark)) and len(seen | {a,c}) < 3:
                continue
            m[k,4*(a-1)+b-1,4*(b-1)+c-1] = 1
    return m

@cache
def path(j, prev, marks, bare):
    r = step(j,True,prev,marks[0],bare)
    for (p,q),g in groupby(zip(marks,marks[1:])):
        r = mul(r,power(step(j,False,p,q,bare),sum(1 for _ in g)))
    return r

def diagonals(words,bare=False):
    r = I
    for j,w in enumerate(words):
        r = mul(r,path(j,words[j-1][-1],w,bare))
    return np.trace(r,axis1=1,axis2=2)

# Independently vary five run parities; include asymmetric gaps and
# also test whether one coloring survives *every* choice of omitted marks.
for mode in ('full','left gaps','alternating gaps','both gaps','all masks simultaneously'):
    hist = Counter()
    best = None
    for slit in range(2,10):
        for lengths in product((1,2),repeat=5):
            words = [(0,)*slit]
            for j,n in enumerate(lengths,1):
                l = int(mode in ('left gaps','both gaps') or (mode=='alternating gaps' and j%2))
                r = int(mode=='both gaps' or (mode=='alternating gaps' and not j%2))
                words.append((0,)*l+(1,)*n+(0,)*r)
            d = diagonals(words, mode=='all masks simultaneously')
            count = int(np.count_nonzero(d))
            hist[count] += 1
            if best is None or count < best[0]:
                best = (count,slit,lengths,d.tolist())
    print(mode, 'histogram #feasible palettes -> #instances', sorted(hist.items()))
    print('minimum (count, slit, five run lengths, 24 diagonal counts):',best)
print('V order:',V)
```
