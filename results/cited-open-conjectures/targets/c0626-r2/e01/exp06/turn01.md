```python
from itertools import combinations_with_replacement, product
from collections import Counter
import numpy as np

h = 2
r, D = 3*h + 1, 6*h + 3
q = 4*r + 1
digit = (1 << q) - 1
tiles = list(combinations_with_replacement(range(9), 4))
# An integer 3*a+b encodes the column (a,b). Polynomial coefficients
# are packed in base 2**q; even all indexed subsets together cannot overflow.
def make(t):
    m = np.zeros((3, 3), dtype=object)
    for mask in range(16):
        s = [x for j, x in enumerate(t) if mask >> j & 1]
        u = -sum(x//3 for x in s) % 3
        v = sum(x%3 for x in s) % 3
        m[u, v] += 1 << (q*len(s))
    return m

M = [[np.roll(make(t), -c, axis=0) for c in range(3)] for t in tiles]
bulk = [i for i,t in enumerate(tiles) if tuple(x//3 for x in t) == (1,1,2,2)]
def bits(m):
    return sum(1 << (5*(3*u+v)+j) for u,v,j in product(range(3),range(3),range(5))
               if (m[u,v] >> (q*j)) & digit)
em = np.array([[bits(m) for m in row] for row in M], dtype=np.uint64)
def environment(p, d):
    return np.uint64(sum(1 << (5*(3*u+v)+j)
                         for u,v,j in product(range(3),range(3),range(5))
                         if (p[v,u] >> (q*(d-j))) & digit))
def coeff(p,e,d):
    return (sum(p[v,u]*e[u,v] for u,v in product(range(3),repeat=2))
            >> (q*d)) & digit

def search():
    hist = Counter()
    survivors = checked = jointly_zero = 0
    first = None
    least_sample = None
    for a,b in product(bulk, repeat=2):
        ab = M[a][0] @ M[b][0]
        marked_ab = {}
        for c in bulk:
            p = ab @ M[c][0]
            p = p @ p
            if (p[0,0] >> (q*D)) & digit:  # every E admits its empty subset
                continue
            ei = np.flatnonzero((em[:,0] & environment(p,D)) == 0)
            if not len(ei):
                continue
            hist[len(ei)] += 1
            survivors += len(ei)
            for x,y,z in product(range(3),repeat=3):
                if (x,y) not in marked_ab:
                    marked_ab[x,y] = M[a][x] @ M[b][y]
                s = marked_ab[x,y] @ M[c][z]
                s = s @ s
                d = D-1
                checked += 3*len(ei)
                fail = np.argwhere((em[ei] & environment(s,d)) == 0)
                jointly_zero += len(fail)
                if len(fail) and first is None:
                    j,w = map(int,fail[0])
                    e = int(ei[j])
                    first = ([tiles[i] for i in (a,b,c,e)], (x,y,z,w),
                             coeff(p,M[e][0],D), coeff(s,M[e][w],d))
                e = int(ei[0])
                n = coeff(s,M[e][0],d)
                if least_sample is None or n < least_sample[0]:
                    least_sample = (n,[tiles[i] for i in (a,b,c,e)],(x,y,z,0))
    print("h,r,D,length:",h,r,D,4*r+1)
    print("bulk choices, E choices, unmarked templates:",len(bulk),len(tiles),len(bulk)**3*len(tiles))
    print("unmarked-zero triples grouped by number of surviving E:",sorted(hist.items()))
    print("unmarked-zero templates, marker assignments tested, jointly zero:",survivors,checked,jointly_zero)
    print("first joint zero:",first)
    print("smallest marked count sampled at first surviving E and c_E=0:",least_sample)

search()
```
