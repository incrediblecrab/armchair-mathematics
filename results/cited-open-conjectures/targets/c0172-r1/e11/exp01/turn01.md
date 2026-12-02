```python
import itertools as it
import pickle
import tempfile
from pathlib import Path
from collections import Counter
from functools import lru_cache
import numpy as np

work = Path(tempfile.mkdtemp(prefix="kempe8-", dir="."))
def edge(a, b):
    return (min(a, b), max(a, b))

# A core is recorded by its abstract edges and its facial outer walk.
# Interior embeddings with identical records have identical extension tests.
def canonical(w, edges, n):
    least = None
    maps = []
    for direction in (w, w[::-1]):
        for i in range(len(w)):
            v = direction[i:] + direction[:i]
            order = tuple(dict.fromkeys(v))
            p = {x:j for j,x in enumerate(order)}
            b = tuple(p[x] for x in v)
            if least is None or b < least:
                least, maps = b, []
            if b == least:
                maps.append(p)
    best = None
    for p in maps:
        rest = sorted(set(range(n)) - p.keys())
        for perm in it.permutations(range(n-len(rest), n)):
            q = dict(p, **{})
            q.update(zip(rest, perm))
            e = tuple(sorted(edge(q[x],q[y]) for x,y in edges))
            if best is None or e < best:
                best = e
    return least, best

trees = {((0,1), ((0,1),))}
for n in range(2,8):
    nxt = set()
    for w,e in trees:
        for i,x in enumerate(w):
            nxt.add(canonical(w[:i]+(x,n)+w[i:], e+(edge(x,n),), n+1))
    trees = nxt

def neighbors(e):
    a = [0]*8
    for x,y in e:
        a[x] |= 1<<y
        a[y] |= 1<<x
    return tuple(a)

# Deleting a nonbridge outer edge exposes its incident triangle. Repeating
# ends in a plane tree. Reverse precisely those steps; deficit never rises.
cores = set(trees)
layer = set(trees)
while layer:
    nxt = set()
    for w,e in layer:
        a = neighbors(e)
        deficit = sum(max(0,3-s.bit_count()) for s in a)
        for i in range(len(w)):
            v = w[i:]+w[:i]
            x,y,z = v[:3]
            if x == z or (a[x]>>z)&1:
                continue
            if deficit - (a[x].bit_count()<3) - (a[z].bit_count()<3) < 6:
                continue
            nxt.add(canonical((x,)+v[2:], e+(edge(x,z),), 8))
    layer = nxt - cores
    cores.update(layer)
cores = sorted(cores)
with (work/"cores.pkl").open("xb") as f:
    pickle.dump(cores,f)
print("data", str(work), "plane trees",len(trees),"core records",len(cores),
      "by edge count",sorted(Counter(len(e) for w,e in cores).items()),flush=True)

# Bit j represents the j-th of all 4^8 arbitrary maps on U.
ids = np.arange(4**8,dtype=np.uint32)
bits = [(1<<((ids>>(2*i))&3)).astype(np.uint8) for i in range(8)]
pop = np.array([x.bit_count() for x in range(16)],dtype=np.uint8)
@lru_cache(None)
def internal(s):
    if not s:
        return np.zeros(4**8,dtype=np.uint8)
    bit = s & -s
    return internal(s-bit) | bits[bit.bit_length()-1]
@lru_cache(None)
def demand(s, ext, target):
    good = pop[internal(s)|ext] >= target
    return int.from_bytes(np.packbits(good,bitorder="little").tobytes(),"little")

def mask(seq):
    return sum(1<<x for x in set(seq))
def patches(w,k):
    found = set()
    L = len(w)
    for i in range(L):
        b = w[i:]+w[:i]+(w[i],)
        for r in range(min(7,L-1)+1):
            m = L-r
            if len(set(b[m:])) != r+1:
                continue
            for cuts in it.combinations_with_replacement(range(m+1),k-1):
                ends = (0,)+cuts+(m,)
                runs = tuple(b[x:y+1] for x,y in zip(ends,ends[1:]))
                if any(len(set(run)) < len(run) for run in runs):
                    continue
                found.add(tuple(mask(run) for run in runs))
    return found

results = Counter()
examples = {}
for ci,(w,e) in enumerate(cores):
    a = neighbors(e)
    for k in (1,2):
        for p in patches(w,k):
            d = tuple(a[i].bit_count()+sum(s>>i&1 for s in p) for i in range(8))
            if min(d)<3:
                continue
            rows = ((0,),) if k==1 else ((0,0),(0,1))
            bad = []
            for row in rows:
                ok = -1
                for i in range(8):
                    ext = 0
                    for s,c in zip(p,row):
                        if s>>i&1:
                            ext |= 1<<c
                    ok &= demand(a[i],ext,min(d[i],3))
                    if not ok:
                        break
                if not ok:
                    bad.append("".join(map(str,row)))
            key = (k,tuple(bad))
            results[key] += 1
            if bad and key not in examples:
                examples[key] = (ci,w,e,p,d)
print("terminal count, exact bad row orbits, number of records")
for key,val in sorted(results.items()):
    print(key,val)
for key,x in examples.items():
    print("first",key,x)
```
