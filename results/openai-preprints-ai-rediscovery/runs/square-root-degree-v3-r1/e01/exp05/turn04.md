```python
# Can any number of triples give a degree <= 7 example with >= 4
# essential blocks? In a smallest such example each of its four slices
# in one block has <= 3 essential blocks. Enumerate those four slices
# up to renaming old blocks, without presupposing a bound of five.
from functools import lru_cache
from itertools import combinations, islice
from collections import Counter, defaultdict
from math import comb, prod
import numpy as np

def tables(s):
    if s == 0:
        yield from (0, 1)
        return
    sub = list(tables(s-1))
    up = {a: [b for b in sub if a & b == a] for a in sub}
    L = 4**(s-1)
    for a in sub:
        for b in up[a]:
            for c in up[b]:
                for d in up[c]:
                    yield a | (b << L) | (c << (2*L)) | (d << (3*L))

templates, by_arity = [], defaultdict(list)
for s in range(4):
    N = 4**s
    pts = [tuple((i >> (2*j)) % 4 for j in range(s)) for i in range(N)]
    M = np.array([[prod(comb(v,u)*(-1)**(v-u) if v>=u else 0 for u,v in zip(x,y))
                   for y in pts] for x in pts], np.int32)
    degree = np.array([sum(x) for x in pts])
    stream = tables(s)
    while batch := list(islice(stream,1024)):
        F = ((np.array(batch,np.uint64)[:,None] >> np.arange(N,dtype=np.uint64)) & 1).astype(np.int32)
        V = F @ M
        for r in np.flatnonzero(~V[:,degree>7].any(axis=1)):
            bits = batch[r]
            nz = np.flatnonzero(V[r])
            if not all(any(pts[i][j] for i in nz) for j in range(s)): continue
            mins = [x for i,x in enumerate(pts) if (bits>>i)&1 and
                    all(not x[j] or not ((bits >> (i-4**j)) & 1) for j in range(s))]
            terms = [(pts[i], int(V[r,i])) for i in nz if degree[i]>=5]
            by_arity[s].append(len(templates))
            templates.append((bits,mins,terms))
print("full-support templates by arity", [len(by_arity[s]) for s in range(4)],flush=True)

# For comparisons of degree layers 5,6,7, pack signed coefficient
# vectors in radix 2^14. Each coordinate in a tested difference of
# signatures is bounded by 8*2^7 < 2^14, so equality is coordinatewise.
indices = [dict() for _ in range(3)]
@lru_cache(None)
def row(t,place):
    sig = [0]*3
    for powers,c in templates[t][2]:
        k = sum(powers)-5
        mono = tuple((i,p) for i,p in zip(place,powers) if p)
        idx = indices[k].setdefault(mono,len(indices[k]))
        sig[k] += c << (14*idx)
    return (t,place,*sig)

@lru_cache(None)
def candidates(u):
    allrows, by7, by76, by765 = [], defaultdict(list), defaultdict(list), defaultdict(list)
    for s,ts in by_arity.items():
        for old in range(min(s,u)+1):
            for shared in combinations(range(u),old):
                place = shared + tuple(range(u,u+s-old))
                for t in ts:
                    z = row(t,place)
                    item = (u+s-old,z)
                    allrows.append(item)
                    by7[z[4]].append(item)
                    by76[z[4],z[3]].append(item)
                    by765[z[4],z[3],z[2]].append(item)
    return allrows,by7,by76,by765

@lru_cache(None)
def le_templates(t,v,lookup):
    # It suffices to test each minimal true point of t, with all
    # variables absent from t set to 0 in v.
    bits = templates[v][0]
    return all((bits >> sum((x[i] if i>=0 else 0) << (2*j)
                            for j,i in enumerate(lookup))) & 1 for x in templates[t][1])

def le(a,b):
    return le_templates(a[0], b[0], tuple(a[1].index(i) if i in a[1] else -1 for i in b[1]))

hist = Counter()
for u,a in candidates(0)[0]:
    for v,b in candidates(u)[1][a[4]]:
        if not le(a,b): continue
        for w,c in candidates(v)[2].get((a[4],2*b[3]-a[3]),()):
            if not le(b,c): continue
            for z,d in candidates(w)[3].get((a[4],3*b[3]-2*a[3],3*c[2]-3*b[2]+a[2]),()):
                if not le(c,d): continue
                essential = z + int(not (a==b==c==d))
                hist[essential] += 1
                if essential>=4 and hist[essential]==1:
                    print("unexpected witness",essential,[(x[1],hex(templates[x[0]][0])) for x in (a,b,c,d)])
print("valid chains by total essential blocks (fresh labels in introduction order)",sorted(hist.items()))
```
