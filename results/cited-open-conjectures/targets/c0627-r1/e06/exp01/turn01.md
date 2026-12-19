```python
import itertools as it
import math
import shutil
import numpy as np
from random import Random

A = np.array([(0,0,0),(0,1,1),(1,0,1),(1,1,0),(1,1,1)], dtype=int)
w = np.array([-1,1,1,1,-2])
I = np.array([[(m >> i) & 1 for i in range(5)] for m in range(1,31)])
rng = Random(330018)
ALL = (1 << 4096) - 1
steps = [4**i for i in range(6)]
wrap = [sum(1 << x for x in range(4096) if (x // s) % 4 == 0) for s in steps]
def minus_g(bits, g):
    for i in g:
        z = bits & wrap[i]
        bits = ((bits ^ z) >> steps[i]) | (z << (3*steps[i]))
    return bits

def even_table(E):
    a = np.zeros(1, dtype=np.int64)
    for i,j in E:
        v = (1 << 48) + sum(int(b) << (8*d) for d,b in enumerate((*A[i],*A[j])))
        a = np.concatenate((a, a+v))
    a = a[(a & sum(1 << (8*d) for d in range(7))) == 0]
    t = 24 - (a >> 49)
    code = sum(((-(a >> (8*d+1)) & 3) << (2*d)) for d in range(6))
    u = np.unique(t*4096 + code)
    L = [0]*25
    for v in u.tolist():
        L[v//4096] |= 1 << (v%4096)
    return L

def margins(cap):
    buckets = [[] for _ in range(25)]
    for h in range(4):
        for v in it.product(*(range(int(d),int(c)+1,4) for d,c in zip(h*w % 4,cap))):
            t = 24 - sum(v)//4
            if 11 <= t <= 24:
                buckets[t].append(v)
    return [np.array(x, dtype=np.int16).reshape(-1,5) for x in buckets]

def full_table(E):
    cap = np.zeros((5,5), dtype=np.int16)
    for i,j in E:
        cap[i,j] = 3
    rows, cols = margins(cap.sum(1)), margins(cap.sum(0))
    cutcaps = I @ cap
    L = [0]*25
    for t in range(11,25):
        R,C = rows[t], cols[t]
        if not len(R) or not len(C):
            continue
        r = (-(R @ A // 4) % 4) @ np.array([1,4,16])
        c = (-(C @ A // 4) % 4) @ np.array([1,4,16])
        supply = R @ I.T
        demand = np.minimum(cutcaps[None,:,:], C[:,None,:]).sum(2)
        ok = np.ones((len(R),len(C)), dtype=bool)
        for k in range(30):
            ok &= supply[:,k,None] <= demand[None,:,k]
        x,y = np.nonzero(ok)
        for z in np.unique(r[x]+64*c[y]).tolist():
            L[t] |= 1 << z
    return L

# A partial high profile D is enough for EVERY completion B>=D of mass 33
# if some t<=33-|D| works for every possible residue of the t padding terms.
def buffer_depth(L, stream, E):
    G = [tuple(i for i,b in enumerate((*A[r],*A[c])) if b) for r,c in E]
    # Normalized universe: all affine differences generate a subgroup.
    pts = np.array([(*A[r],*A[c]) for r,c in E])
    H = np.zeros((1,6), dtype=int)
    for d in pts[1:] - pts[0]:
        H = np.unique(((H[:,None,:]+np.arange(4)[None,:,None]*d) % 4).reshape(-1,6),axis=0)
        if len(H)==4096:
            break
    U = [sum(1 << int(z) for z in ((H+h*pts[0])%4) @ np.array(steps)) for h in range(4)]
    D = L[:] + [0]
    for n in range(len(stream)+1):
        for t in range(min(24,33-n),-1,-1):
            if (t==0 and D[0]&1) or D[t] & U[t%4] == U[t%4]:
                return n,t
        if n < len(stream):
            g = G[stream[n]]
            D = [a | minus_g(b,g) for a,b in zip(D,D[1:])] + [0]
    return None

grid = list(it.product(range(5),repeat=2))
holes = [
    grid[:7],
    [(i,i) for i in range(5)]+[(0,1),(1,0)],
    [(i,j) for i in (0,4) for j in (0,1,4)]+[(1,4)],
    [(i,4) for i in range(5)]+[(4,1),(4,2)],
] + [rng.sample(grid,7) for _ in range(4)]
print("compiler",shutil.which("g++"),flush=True)
for missing in holes:
    E = [z for z in grid if z not in missing]
    e, f = even_table(E), full_table(E)
    assert all(x & ~y == 0 for x,y in zip(e,f))
    # Nine 3s, six 1s, three 0s: h=9, not one of the closed histograms.
    B = [3]*9+[1]*6+[0]*3
    rng.shuffle(B)
    stream = [i for i,b in enumerate(B) for _ in range(b)]
    rng.shuffle(stream)
    distinct_first = list(dict.fromkeys(stream))
    tail = stream.copy()
    for i in distinct_first:
        tail.remove(i)
    print("holes", [5*i+j for i,j in missing],
          "even/full max", max(map(int.bit_count,e)), max(map(int.bit_count,f)),
          "full sizes t=13..20", [v.bit_count() for v in f[13:21]],
          "buffer (depth,padding) even/full",buffer_depth(e,distinct_first+tail,E),
          buffer_depth(f,distinct_first+tail,E), flush=True)
```
