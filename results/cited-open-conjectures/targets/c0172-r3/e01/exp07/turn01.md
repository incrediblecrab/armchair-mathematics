```python
from itertools import product, combinations
from functools import lru_cache
import numpy as np

# Outer and inner triangles are indexed 0,1,2. Opposite equal-index
# vertices are nonadjacent. Bit i guards (O_j,O_k,I_i); bit 3+i
# guards (I_j,I_k,O_i). A guard is adjacent to all three face corners.
C = range(4)
triples = list(product(C, repeat=3))
reps = [(0,0,0), (0,0,1), (0,1,0), (0,1,1), (0,1,2)]
bits = np.array([1 << x for x in C], dtype=np.uint16)
pop = np.array([x.bit_count() for x in range(16)])
side = [tuple(j for j in range(3) if j != i) + (3+i,) for i in range(3)]
side += [tuple(3+j for j in range(3) if j != i) + (i,) for i in range(3)]

@lru_cache(None)
def guard_add(mask):
    faces = [side[f] for f in range(6) if mask >> f & 1]
    add = np.zeros((4**len(faces), 6), dtype=np.uint16)
    n = np.arange(len(add))
    for k, face in enumerate(faces):
        add[:, face] |= bits[(n >> (2*k)) & 3, None]
    return add

tables = {}
rainbow_step = {}
for mask in range(64):
    T = np.zeros((2, len(reps), 4096), dtype=bool)
    # Stronger shell interface: rainbow inner triangle, no help from
    # inside it, and all six shell corners already see three colors.
    strong = False
    for oi, O in enumerate(reps):
        for I in triples:
            colors = O + I
            if any(mask >> f & 1 and len({colors[v] for v in face}) < 3
                   for f, face in enumerate(side)):
                continue
            base = [sum(1 << x for x in {colors[w] for w in range(6)
                                          if w % 3 != v % 3}) for v in range(6)]
            a = guard_add(mask) | np.array(base, dtype=np.uint16)
            out = a[:,0] | (a[:,1] << 4) | (a[:,2] << 8)
            inside = a[:,3:]
            ok = (pop[inside] >= 3).all(axis=1)
            T[0,oi,out[ok]] = True
            if len(set(I)) == 3:
                if O == (0,1,2) and (ok & (pop[a[:,:3]] >= 3).all(axis=1)).any():
                    strong = True
                ok_cap = np.zeros(len(a), dtype=bool)
                for b in bits:
                    ok_cap |= (pop[inside | b] >= 3).all(axis=1)
                T[1,oi,out[ok_cap]] = True
    tables[mask] = T
    rainbow_step[mask] = strong

def counts(mask, cap):
    return tuple(int(n) for n in tables[mask][cap].sum(axis=1))

print("one-shell exact outer-mask counts; corner patterns", reps)
for m in (0,1,7,9,21,42,56,63):
    print("lateral mask", m, "bare cap", counts(m,0), "guarded cap", counts(m,1))
print("distinct exact height-one tables among 64 masks x 2 caps:",
      len({tables[m][cap].tobytes() for m in tables for cap in (0,1)}))
print("masks failing rainbow-to-rainbow self-sufficient shell:",
      [m for m in range(64) if not rainbow_step[m]])

# K_{2,4} plus a path on the four nonpoles: six bounded faces.
F = [(p,i,i+1) for p in (0,1) for i in (2,3,4)]
adj = [set() for _ in range(6)]
for face in F:
    for u,v in combinations(face,2):
        adj[u].add(v)
        adj[v].add(u)
# A nonempty face patch is provisionally required to have a rainbow
# interface and to satisfy all its corners; bare faces contribute no help.
joins = [0]*64
bare_proper = 0
for c in product(C, repeat=6):
    bad = {v for v in range(6) if len({c[w] for w in adj[v]}) < min(3,len(adj[v]))}
    if not bad and all(c[v] != c[w] for v in range(6) for w in adj[v]):
        bare_proper += 1
    rainbow = sum(1 << i for i,t in enumerate(F) if len({c[v] for v in t}) == 3)
    s = rainbow
    while True:
        if all(any(s >> i & 1 and v in f for i,f in enumerate(F)) for v in bad):
            joins[s] += 1
        if not s:
            break
        s = (s-1) & rainbow
print("seed bare valid and bare proper-valid:", joins[0], bare_proper)
print("seed interface join counts, masks 0..63:", joins)
```
