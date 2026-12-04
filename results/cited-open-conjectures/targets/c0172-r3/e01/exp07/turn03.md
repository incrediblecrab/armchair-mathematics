```python
from itertools import product
from functools import lru_cache
from collections import Counter
import numpy as np

# Power the exact mask relation to its first repeat for every fixed
# lateral mask and both caps. No domination or rainbow pruning.
C = range(4)
triples = list(product(C, repeat=3))
reps = [(0,0,0), (0,0,1), (0,1,0), (0,1,1), (0,1,2)]
N = len(reps) * 4096
bits = np.array([1 << x for x in C], dtype=np.uint16)
faces = [tuple(j for j in range(3) if j != i) + (3+i,) for i in range(3)]
faces += [tuple(3+j for j in range(3) if j != i) + (i,) for i in range(3)]
K = np.array([[(a | b).bit_count() >= 3 for b in range(16)]
              for a in range(16)], dtype=np.uint8)

def cmask(colors):
    return sum(1 << x for x in set(colors))

def pack(a):
    return a[...,0] | (a[...,1] << 4) | (a[...,2] << 8)

def terminal(guard):
    t = np.zeros((5,4096), dtype=np.uint8)
    for r,O in enumerate(reps):
        if guard and len(set(O)) < 3:
            continue
        base = np.array([cmask(O[j] for j in range(3) if i != j)
                         for i in range(3)], dtype=np.uint16)
        for g in (bits if guard else [0]):
            t[r,pack(base | g)] = 1
    return t.tobytes()

@lru_cache(maxsize=256)
def accepts(table):
    # For every supplied triple of external masks, is some child
    # row compatible at all three retiring vertices simultaneously?
    t = np.frombuffer(table, dtype=np.uint8).reshape(5,16,16,16)
    for axis in (1,2,3):
        a = np.moveaxis(t,axis,-1)
        t = np.moveaxis(((a @ K) != 0).astype(np.uint8),-1,axis)
    return t.ravel()

configs = []
for r,O in enumerate(reps):
    for I in triples:
        colors = O + I
        order = list(dict.fromkeys(I + tuple(C)))
        rename = [order.index(x) for x in C]
        ir = reps.index(tuple(rename[x] for x in I))
        lut = np.array([cmask(rename[x] for x in C if b & (1 << x))
                        for b in range(16)], dtype=np.uint16)
        eligible = sum(1 << f for f,F in enumerate(faces)
                       if len({colors[v] for v in F}) == 3)
        base = np.array([cmask(colors[w] for w in range(6) if w%3 != v%3)
                         for v in range(6)], dtype=np.uint16)
        configs.append((r,ir,lut,eligible,base))

def relation(mask):
    selected = [f for f in range(6) if mask & (1 << f)]
    n = np.arange(4**len(selected))
    guards = np.zeros((len(n),6), dtype=np.uint16)
    for k,f in enumerate(selected):
        guards[:,faces[f]] |= bits[(n >> (2*k)) & 3,None]
    keys = []
    for r,ir,lut,eligible,base in configs:
        if mask & ~eligible:
            continue
        a = guards | base
        dest = r*4096 + pack(a[:,:3]).astype(np.int32)
        src = ir*4096 + pack(lut[a[:,3:]]).astype(np.int32)
        keys.append(dest*N + src)
    keys = np.unique(np.concatenate(keys))
    return keys//N, keys%N

caps = [terminal(False), terminal(True)]
cycles = Counter()
all_tables = set(caps)
by_height = [set() for _ in range(7)]
relation_sizes = []
unresolved = []
for mask in range(64):
    dest,src = relation(mask)
    relation_sizes.append(len(src))
    for cap,start in enumerate(caps):
        t = start
        seen = {}
        history = []
        for h in range(33):
            if t in seen:
                first,period = seen[t],h-seen[t]
                cycles[first,period] += 1
                for k,S in enumerate(by_height):
                    S.add(history[k if k < h else first+(k-first)%period])
                break
            history.append(t)
            seen[t] = h
            all_tables.add(t)
            out = np.zeros(N,dtype=np.uint8)
            out[dest[accepts(t)[src] != 0]] = 1
            t = out.tobytes()
            if h == 0 and mask in (0,63):
                print("one-shell check", mask, cap, out.reshape(5,-1).sum(axis=1).tolist())
        else:
            unresolved.append((mask,cap))
print("one-shell relation sizes, min/max:",min(relation_sizes),max(relation_sizes))
print("(first periodic height, period): parameter count", sorted(cycles.items()))
print("not periodic by height 32:",unresolved)
print("distinct exact interfaces at each height 0..6 (resolved orbits):",
      [len(S) for S in by_height])
print("distinct exact interfaces across all computed heights:",len(all_tables))
```
