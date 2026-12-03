```python
import numpy as np
from collections import Counter
from math import comb, prod

q = 16
basis = [1, 2, 4, 8, 16]
vertices = basis + [31 ^ b for b in basis] + [0, 17, 18, 20, 24]
caps = [15]*10 + [1]*5
G = np.array([[(v >> j) & 1 for j in range(5)] for v in vertices], dtype=np.int16)
bits = np.array([[(v >> j) & 1 for j in range(5)] for v in range(32)], dtype=np.int16)
assert sum(caps) == 155

# D[l,t]: choose l half-counts from the ten heavy types, each at most 7.
dp = np.zeros((41,) + (8,)*5, dtype=bool)
dp[(0,)*6] = True
history = [dp.copy()]
for g in G[:10]:
    for w in (1, 2, 4):
        shifted = np.roll(dp[:-w], tuple(w*g), axis=(1,2,3,4,5))
        dp[w:] |= shifted
    history.append(dp.copy())
print("q16 D sizes:", {l:int(dp[l].sum()) for l in range(33,41)})

masks = np.arange(1 << 15, dtype=np.int32)
E = ((masks[:,None] >> np.arange(15)) & 1).astype(np.int16)
sums = E @ G
sizes = E.sum(axis=1)
eligible = masks[((sizes % 2) == 0) & ((sums % 2) == 0).all(axis=1)]
rows = {}
for m in map(int, eligible):
    l = (80-int(sizes[m]))//2
    targets = (-sums[m]//2 - 4*bits) % 8
    good = dp[(l,) + tuple(targets.T)]
    rows[m] = sum(1 << int(t) for t in np.flatnonzero(good))
print("eligible masks:", len(rows), "witness-producing twist sums per mask:",
      sorted(Counter(v.bit_count() for v in rows.values()).items()))
print("fixed-only masks (mask, witness for actual twist 0):",
      [(m, bool(v & 1)) for m,v in rows.items() if not (m >> 5)])

def profile(m,t):
    l = (80-int(sizes[m]))//2
    a = (-sums[m]//2 - 4*bits[t]) % 8
    y = [0]*15
    for i in reversed(range(10)):
        for n in range(min(7,l)+1):
            b = (a - n*G[i]) % 8
            if history[i][(l-n,) + tuple(b)]:
                y[i] = n
                l, a = l-n, b
                break
        else:
            raise AssertionError("invalid predecessor")
    x = 2*np.array(y) + E[m]
    assert l == 0 and not a.any() and x.sum() == 80 and np.all(x <= caps)
    assert not ((x @ G + 8*bits[t]) % 16).any()
    return x.tolist()

universal = sorted((m for m,v in rows.items() if v == (1 << 32)-1),
                   key=lambda m:(m.bit_count(),m))
if universal:
    m = universal[0]
    ps = [profile(m,t) for t in range(32)]
    indexed = [prod(comb(c,n) for c,n in zip(caps,p)) for p in ps]
    print("universal masks:",len(universal), "first mask:",m,
          "odd vertices:",[vertices[i] for i in range(15) if (m>>i)&1])
    print("first mask: all 32 profiles verified, minimum indexed contribution:",min(indexed))
    for t in (0,31):
        print("twist XOR",t,"profile",ps[t],"ordinary base sum",list(np.array(ps[t])@G),
              "indexed contribution",indexed[t])
else:
    from pysat.solvers import Solver
    tables = sorted(((m,v) for m,v in rows.items() if v),
                    key=lambda kv:(-kv[1].bit_count(),kv[0].bit_count(),kv[0]))
    with Solver(name='g4') as solver:
        nxt = 51
        cache = {(1<<i,j):1+5*i+j for i in range(10) for j in range(5)}
        def xorvar(u,j):
            global nxt
            key = u,j
            if key not in cache:
                b = u & -u
                x,y = xorvar(b,j),xorvar(u^b,j)
                z = nxt
                nxt += 1
                for c in ([x,y,-z],[-x,-y,-z],[x,-y,z],[-x,y,z]):
                    solver.add_clause(c)
                cache[key] = z
            return cache[key]
        active, maskof = [], {}
        for m,v in tables:
            u = m >> 5
            if not u:
                assert not (v & 1)
                continue
            vs = [xorvar(u,j) for j in range(5)]
            gate = nxt
            nxt += 1
            active.append(gate)
            maskof[gate] = m
            for t in range(32):
                if (v>>t)&1:
                    solver.add_clause([-gate] + [-x if (t>>j)&1 else x for j,x in enumerate(vs)])
        solver.conf_budget(300000)
        res = solver.solve_limited(assumptions=active)
        print("avoidance SAT:",res)
        if res is False:
            core = solver.get_core()
            for a in list(core):
                trial = [b for b in core if b != a]
                solver.conf_budget(8000)
                if solver.solve_limited(assumptions=trial) is False:
                    core = trial
            print("UNSAT core (mask, allowed twist XORs):",
                  [(maskof[a],[t for t in range(32) if not ((rows[maskof[a]]>>t)&1)]) for a in core])
        elif res is True:
            pos = set(x for x in solver.get_model() if x>0)
            h = [0]*5 + [sum(1<<j for j in range(5) if 1+5*i+j in pos) for i in range(10)]
            from functools import reduce
            from operator import xor
            hits = sum((v >> reduce(xor,(h[i] for i in range(15) if (m>>i)&1),0))&1
                       for m,v in rows.items())
            assert hits == 0
            print("COUNTEREXAMPLE q16: base vertices",vertices,"caps",caps,"label masks",h,
                  "exact number of feasible parity masks",hits,"N80=0")
```
