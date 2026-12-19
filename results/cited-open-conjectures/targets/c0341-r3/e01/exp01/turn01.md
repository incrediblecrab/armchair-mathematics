```python
from itertools import product, combinations
from functools import lru_cache
from collections import Counter
import numpy as np

# O_i I_i has length p_i, O_i I_{i+1} has length q_i, I_i P has length t_i.
# Length 8 represents any length >=4 for coloring. Using 8 only relaxes
# the odd-girth filter: no cycle through such a path can have length <7.
L = (1, 2, 3, 8)
shape = (4,) * 12
adj = [dict() for _ in range(14)]
def edge(a, b, j=-1):
    adj[a][b] = adj[b][a] = j

for i in range(4):
    edge(i, (i+1)%4)
for h in range(2):
    I = [4+5*h+i for i in range(4)]
    for i in range(4):
        o = (i+h)%4
        edge(I[i], I[(i+1)%4])
        edge(o, I[i], i)
        edge(o, I[(i+1)%4], 4+i)
        edge(I[i], 8+5*h, 8+i)

# Enumerating every simple core cycle of at most five edges is an exact
# threshold test: an odd cycle violating girth 7 has length 3 or 5.
cycles = set()
def walk(path, tags):
    for w,j in adj[path[-1]].items():
        if w == path[0] and len(path) >= 3 and path[1] < path[-1]:
            cycles.add(tuple(sorted(tags+(j,))))
        elif len(path) < 5 and w > path[0] and w not in path:
            walk(path+(w,), tags+(j,))
for v in range(14):
    walk((v,), ())
eligible = np.ones(shape, dtype=bool)
for tags in cycles:
    ids = sorted(set(tags)-{-1})
    for vals in product(range(3), repeat=len(ids)):
        lengths = dict(zip(ids, vals))
        n = sum(1 if j == -1 else L[lengths[j]] for j in tags)
        if n in (3,5):
            key = [slice(None)]*12
            for j,val in lengths.items():
                key[j] = val
            eligible[tuple(key)] = False

# Compute all Pareto-minimal eligible tuples. The orders 1<3<8 and
# 2<8 preserve eligibility and only relax endpoint overlap constraints.
minimal = eligible.copy()
for j in range(12):
    a = np.moveaxis(minimal,j,0)
    e = np.moveaxis(eligible,j,0)
    a[2] &= ~e[0]
    a[3] &= ~(e[1] | e[2])
mins = np.argwhere(minimal)
def rot(x,s):
    return tuple(x[b+(i+s)%4] for b in (0,4,8) for i in range(4))
reps = [tuple(map(int,x)) for x in mins if tuple(x)==min(rot(x,s) for s in range(4))]
print("Eligible / all:", int(eligible.sum()), "/", eligible.size,
      "minimal:", len(mins), "rotation representatives:", len(reps))

# Enumerate (5:2) endpoint assignments exactly. Modulo palette permutation,
# the following are all three colorings of the outside square.
pairs = [sum(1<<j for j in c) for c in combinations(range(5),2)]
outside = [(3,12,3,12), (3,12,3,20), (3,12,17,12)]
inside = [(a,b,c,d) for a,b,c,d in product(pairs, repeat=4)
          if not ((a&b)|(b&c)|(c&d)|(d&a))]
allow = ((0,2,3),(1,2,3),(1,3))  # length indices allowing overlap 0,1,2
@lru_cache(None)
def codes(z):
    return [64*a+16*b+4*c+d for a,b,c,d in product(*(allow[i] for i in z))]
@lru_cache(None)
def codebits(z):
    return sum(1<<i for i in codes(z))
def overlaps(a,b):
    return tuple((x&y).bit_count() for x,y in zip(a,b))
status = np.zeros((65536,256),dtype=np.uint8)
for bit,O in enumerate(outside):
    rows = [0]*65536
    for I in inside:
        t = 0
        for pole in pairs:
            t |= codebits(overlaps(I,(pole,)*4))
        pc = codes(overlaps(O,I))
        qc = codes(overlaps(O,I[1:]+I[:1]))
        for p in pc:
            base = 256*p
            for q in qc:
                rows[base+q] |= t
    raw = np.frombuffer(b''.join(r.to_bytes(32,'little') for r in rows),
                        dtype=np.uint8).reshape(-1,32)
    status |= np.unpackbits(raw,axis=1,bitorder="little") << bit
status = status.reshape(shape)
print("Status bits 1,2,4 denote attainable D=0,+1,-1 at fold 1.")
for name,sel in (("eligible",eligible),("minimal",minimal)):
    print(name, np.bincount(status[sel],minlength=8).tolist())
print("Minimal representatives unresolved by fold 1 (status 0,2,4):")
hard = [x for x in reps if status[x] in (0,2,4)]
print("count",len(hard))
for x in hard[:15]:
    print(tuple(L[i] for i in x), "status",int(status[x]))
print("First minimal representative of each observed status:")
for m in sorted(set(int(status[x]) for x in reps)):
    x = next(x for x in reps if status[x]==m)
    print(m, tuple(L[i] for i in x))
```
