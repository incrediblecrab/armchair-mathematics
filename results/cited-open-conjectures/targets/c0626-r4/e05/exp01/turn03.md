```python
from itertools import combinations, permutations
from collections import Counter
import numpy as np
from pysat.solvers import Solver

I = np.arange(32, dtype=np.uint8)
bits = ((I[:, None] >> np.arange(5)) & 1).astype(np.uint8)
W = 1 << np.arange(5)
pc = bits.sum(axis=1).astype(np.int16)
s = pc[:, None] + 2 * pc[None, :]
r = s + 4 * pc[31 ^ (I[:, None] | I[None, :])]
perms = (bits[:, list(permutations(range(5)))] @ W).astype(np.uint8).T

# A linear map K:F_2^6 -> F_2^5 represents K(p,0)=Hp,
# K(p,1)=Hp+c0. Variable 5*p+i+1 is output bit i at input p.
linear = []
for p in range(64):
    for i in range(5):
        d = 5*p+i+1
        b = p & -p
        if not p:
            linear.append([-d])
        elif b != p:
            x, y = 5*b+i+1, 5*(p^b)+i+1
            linear.extend([[x,y,-d],[x,-y,d],[-x,y,d],[-x,-y,-d]])
def exclusions(dom, offset):
    return [[(5*(offset+int(p))+i+1) * (-1 if int(h) >> i & 1 else 1)
             for i in range(5)] for p,h in zip(*np.where(~dom))]
def model_masks(solver):
    pos = set(v for v in solver.get_model() if v > 0)
    return [sum((1 << i) for i in range(5) if 5*p+i+1 in pos)
            for p in range(64)]

seen = set()
pending = []
stats = Counter()
for cols in combinations(range(1,32),5):
    if cols in seen:
        continue
    orbit = set(map(tuple, np.sort(perms[:,cols],axis=1).tolist()))
    seen.update(orbit)
    bp = bits @ bits[list(cols)]
    q = ((bp & 1) @ W).astype(np.uint8)
    if np.unique(q).size != 32:
        continue
    m = len(orbit)
    stats["all bases"] += m
    carry = (((bp >> 1) & 1) @ W).astype(np.uint8)
    high = carry[:,None,None] ^ I[None,:,None] ^ q[None,None,:]
    ys, yr = s[q[:,None,None],high], r[q[:,None,None],high]
    xs, xr = s[:,None,:], r[:,None,:]
    g0 = ~((xs==yr) | (xr==ys)).any(axis=2)
    g2 = ~((xs==yr-1) | (xr-1==ys)).any(axis=2)
    g0[0,1:] = False
    if not g0.any(axis=1).all():
        continue
    E = g0[None,:,:] & g2[:,I[:,None]^I[None,:]].transpose(1,0,2)
    if E.any(axis=2).all(axis=1).any():
        pending.append((cols,m,g0,g2))
        stats["independent even domains"] += m

assert stats["all bases"] == 83328 and stats["independent even domains"] == 3200
print("starting exact linearity test on",len(pending),"orbits",flush=True)
survivors = []
for cols,m,g0,g2 in pending:
    with Solver(name="g4", bootstrap_with=linear + exclusions(g0,0)) as solver:
        if not solver.solve():
            continue
        stats["linear H at a=0 among pending"] += m
        solver.append_formula(exclusions(g2,32))
        if not solver.solve():
            continue
        vals = model_masks(solver)
        h = [vals[1<<i] for i in range(5)]
        c0 = vals[32]
        # Verify the SAT model on all 2*4^5 even-short inputs directly.
        B = bits[list(cols)].astype(int) + 2*bits[h].astype(int)
        z = (bits[:,None,:] + 2*bits[None,:,:]).reshape(-1,5).astype(int)
        for a in (0,2):
            y = (z @ B + a*bits[c0]) % 4
            def lengths(a,z):
                return (a + 4*z.sum(axis=1),
                        1 + (a-1)%4 + ((4*z-1)%16).sum(axis=1))
            assert all(not np.any(np.abs(j-k)==1)
                       for j in lengths(a,z) for k in lengths(a,y))
        survivors.append((cols,m,h,c0))
        stats["joint linear H,c0 at a=0,2"] += m
print("weighted counts:",dict(stats))
print("surviving orbit count:",len(survivors))
print("surviving representatives (binary columns, orbit size, one H by columns, c0):")
for row in survivors:
    print(*row)
```
