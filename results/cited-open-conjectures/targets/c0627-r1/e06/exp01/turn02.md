```python
import itertools as it
import time
from random import Random
import numpy as np

A = np.array([(0,0,0),(0,1,1),(1,0,1),(1,1,0),(1,1,1)], dtype=int)
w = np.array([-1,1,1,1,-2])
I = np.array([[(m >> i) & 1 for i in range(5)] for m in range(1,31)])
grid = list(it.product(range(5), repeat=2))
steps = [4**i for i in range(6)]
ALL = (1 << 4096)-1
wrap = [sum(1 << x for x in range(4096) if (x//s)%4 == 0) for s in steps]
G = {p:tuple(i for i,b in enumerate((*A[p[0]],*A[p[1]])) if b) for p in grid}

def minus_g(bits, g):
    if bits == 0 or bits == ALL:
        return bits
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
    L = [0]*25
    for v in np.unique(t*4096 + code).tolist():
        L[v//4096] |= 1 << (v%4096)
    return L

def margins(cap):
    buckets = [[] for _ in range(25)]
    for h in range(4):
        for v in it.product(*(range(int(d),int(c)+1,4) for d,c in zip(h*w % 4,cap))):
            t = 24-sum(v)//4
            if 11 <= t <= 24:
                buckets[t].append(v)
    return [np.array(x, dtype=np.int16).reshape(-1,5) for x in buckets]

def full_table(E):
    cap = np.zeros((5,5), dtype=np.int16)
    for p in E:
        cap[p] = 3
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

# Online minimax: the adversary announces each B_i before we choose Y_i.
# D[m][t] contains the starting residues from which we can force a hit,
# when m high units remain to be announced and t have already been selected.
# At the terminal node m=0 and the winning masks are exactly L[t].
def game(E,L,mass=33):
    D = {0:L}
    n = len(E)
    for k,p in enumerate(reversed(E),1):
        H = {}
        for m in range(max(0,mass-3*(n-k)), min(mass,3*k)+1):
            upto = min(24,mass-m)
            win = [ALL]*(upto+1)
            for b in range(max(0,m-3*(k-1)), min(3,m)+1):
                old = D[m-b]
                # After j iterations opt[t] = union_{0<=y<=j} (old[t+y]-y*g).
                opt = old[:]
                for j in range(b):
                    opt = [v | minus_g(opt[t+1],G[p]) if t+1<len(opt) else v
                           for t,v in enumerate(old)]
                win = [u & v for u,v in zip(win,opt)]
            H[m] = win
        D = H
    return D[mass][0]

rng = Random(330018)
holes = [
    grid[:7],
    [(i,i) for i in range(5)]+[(0,1),(1,0)],
    [(i,j) for i in (0,4) for j in (0,1,4)]+[(1,4)],
    [(i,4) for i in range(5)]+[(4,1),(4,2)],
] + [rng.sample(grid,7) for _ in range(4)]
for missing in holes:
    start = time.monotonic()
    E = [z for z in grid if z not in missing]
    e,f = even_table(E),full_table(E)
    assert all(x & ~y == 0 for x,y in zip(e,f))
    results = []
    for order in [E, rng.sample(E,len(E)), rng.sample(E,len(E))]:
        a,b = game(order,e),game(order,f)
        assert not a & ~b
        results.append((a&1,a.bit_count(),b&1,b.bit_count()))
    print("holes", [5*i+j for i,j in missing],
          "(even root,even #,full root,full #)",results,
          "seconds",round(time.monotonic()-start,2),flush=True)
```
