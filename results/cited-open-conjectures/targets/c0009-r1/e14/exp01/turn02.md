```python
from itertools import combinations
from functools import lru_cache
from collections import Counter, defaultdict
from threading import Timer
import random
import time
import numpy as np
from pysat.card import ITotalizer
from pysat.solvers import Solver

start = time.monotonic()
deadline = start + 278
blocks = [
    [512,928,1023,512,1023,512,1023,1023,1023],
    [1 << i for i in range(10)],
    [0,3,11,131,15,31,191,511,95,511,1023],
    [0,3,31,95] + [511]*6,
    [511,511,0,511,511,0,511,95,0],
]
off = np.cumsum([0]+list(map(len,blocks))).tolist()
n = off[-1]
S = np.triu(np.ones((n,n),dtype=np.int64),1)
interfaces = []
for k,A in enumerate(blocks):
    S[off[k]:off[k+1],off[k]:off[k+1]] = 0
    if k < 4:
        M = np.array([[(x & y) == (y if k == 0 else x)
                       for y in blocks[k+1]] for x in A],dtype=np.int64)
        interfaces.append(M)
        S[off[k]:off[k+1],off[k+1]:off[k+2]] = M
P = interfaces[0]
for M in interfaces[1:]:
    P = P @ M
S[:off[1],off[-2]:] = P == 0

def certificate(B):
    R = np.triu(np.ones_like(B),1)-B
    D = H = R
    for m in range(3,13):
        D,H = (R*(H[::-1].cumsum(axis=0)[::-1]-H),
               R*(D.cumsum(axis=1)-D))
    B2 = B@B
    return int(D.sum()),int(H.sum()),int((B*(B2@B2)).sum())

assert certificate(S) == (2,2,0)
edges = list(combinations(range(n),2))
E = [[0]*n for _ in range(n)]
seed = [False]
for v,(i,j) in enumerate(edges,1):
    E[i][j] = v
    seed.append(bool(S[i,j]))
N = len(edges)
adds = [v for v in range(1,N+1) if not seed[v]]
blues = [v for v in range(1,N+1) if seed[v]]
K = 32
card = ITotalizer(lits=adds,ubound=K,top_id=N)
sat = Solver(name='g4',bootstrap_with=card.cnf.clauses)
put = sat.add_clause
top = card.top_id
def fresh():
    global top
    top += 1
    return top

# Full red avoidance. L: low-first with minimum exactly i and maximum <=j.
# H: high-first with maximum exactly j and minimum >=i.
for m in range(2,13):
    L = [[0]*n for _ in range(n)]
    H = [[0]*n for _ in range(n)]
    for i in range(n):
        for j in range(i+m-1,n):
            x = E[i][j]
            if m == 12:
                put([x,-prevH[i+1][j]])
                put([x,-prevL[i][j-1]])
                continue
            l,h = fresh(),fresh()
            L[i][j],H[i][j] = l,h
            put([x,l] if m == 2 else [x,-prevH[i+1][j],l])
            put([x,h] if m == 2 else [x,-prevL[i][j-1],h])
    if m < 12:
        for i in range(n):
            for j in range(i+m,n):
                put([-L[i][j-1],L[i][j]])
                put([-H[i+1][j],H[i][j]])
        prevL,prevH = L,H

# Full blue avoidance by splitting every four-edge increasing path at its middle.
T = [[0]*n for _ in range(n)]
for i in range(n):
    for j in range(i+2,n):
        T[i][j] = fresh()
        for v in range(i+1,j):
            put([-E[i][v],-E[v][j],T[i][j]])
for i in range(n):
    for j in range(i+4,n):
        for v in range(i+2,j-1):
            put([-T[i][v],-T[v][j],-E[i][j]])

# Redundant direct path clauses for paths already red or just one edge from red.
def children(i,j,m,h):
    if h:
        for t in range(i+m-2,j):
            yield i,t
    else:
        for t in range(i+1,j-m+3):
            yield t,j

@lru_cache(None)
def paths(i,j,m,h,q):
    q -= seed[E[i][j]]
    if q < 0:
        return 0
    if m == 2:
        return 1
    return sum(paths(a,b,m-1,1-h,q) for a,b in children(i,j,m,h))

roots = [(i,j,12,h) for i in range(n) for j in range(i+11,n) for h in (0,1)]
pure = set()
family = defaultdict(set)
def emit(i,j,m,h,q,offset,step,cl):
    e = E[i][j]
    cl.append(e)
    q -= seed[e]
    if m == 2:
        old = [v for v in cl if seed[v]]
        mask = sum(1 << v for v in cl if not seed[v])
        group = family[old[0]] if old else pure
        if mask not in group:
            group.add(mask)
            put(cl.copy())
    else:
        for a,b in children(i,j,m,h):
            z = paths(a,b,m-1,1-h,q)
            if (-offset)%step < z:
                emit(a,b,m-1,1-h,q,offset,step,cl)
            offset += z
    cl.pop()

for q in (0,1):
    num = sum(paths(*root,q) for root in roots)
    step = max(1,(num+199999)//200000)
    offset = 0
    for root in roots:
        z = paths(*root,q)
        if (-offset)%step < z:
            emit(*root,q,offset,step,[])
        offset += z
    print("seed paths with at most",q,"blue edges:",num,"clause sampling stride",step,flush=True)
assert len(pure) == 4

# If original blue e is deleted, every mask in pure or family[e] needs an
# addition. Pairwise disjoint masks give a certified lower bound on that cost.
rng = random.Random(4705)
need = [0]*(N+1)
for e in blues:
    masks = sorted(pure | family[e])
    for trial in range(10):
        if trial:
            rng.shuffle(masks)
        used = k = 0
        for mask in masks:
            if not used & mask:
                used |= mask
                k += 1
        need[e] = max(need[e],k)
print("disjoint-path lower bounds for deleting one original blue:",
      sorted(Counter(need[e] for e in blues).items()),flush=True)
del family
paths.cache_clear()

# Every seed C5 with only one missing blue edge gives a direct clause.
# When all four original blue edges are forced, its fifth edge cannot be added.
ban = [0]*(N+1)
near_cycles = 0
for a,b,c,d,e in combinations(range(n),5):
    u,v,w,y,z = E[a][b],E[b][c],E[c][d],E[d][e],E[a][e]
    if seed[u]+seed[v]+seed[w]+seed[y]+seed[z] != 4:
        continue
    cyc = (u,v,w,y,z)
    put([-t for t in cyc])
    missing = next(t for t in cyc if not seed[t])
    ban[missing] = max(ban[missing],min(need[t] for t in cyc if seed[t]))
    near_cycles += 1
print("one-missing-blue cycles:",near_cycles,"SAT vars/clauses:",
      sat.nof_vars(),sat.nof_clauses(),"setup seconds",round(time.monotonic()-start,2),flush=True)

for k in range(3,K+1):
    remaining = deadline-time.monotonic()
    if remaining <= 1:
        break
    positive = [e for e in blues if need[e] > k]
    negative = [-e for e in adds if ban[e] > k]
    assumptions = [-card.rhs[k]]+positive+negative
    sat.set_phases([e if seed[e] else -e for e in range(1,N+1)])
    tick = time.monotonic()
    timer = Timer(remaining,sat.interrupt)
    timer.daemon = True
    timer.start()
    try:
        res = sat.solve_limited(assumptions=assumptions,expect_interrupt=True)
    finally:
        timer.cancel()
        timer.join()
        sat.clear_interrupt()
    print("addition bound",k,("SAT" if res else "UNSAT" if res is False else "UNKNOWN"),
          "forced original blue/red",len(positive),len(negative),
          "seconds",round(time.monotonic()-tick,2),
          "cumulative conflicts",sat.accum_stats()["conflicts"],flush=True)
    if res is None:
        break
    if res:
        model = {v for v in sat.get_model() if v > 0}
        B = np.zeros_like(S)
        for v,e in enumerate(edges,1):
            B[e] = v in model
        added = [e for e in edges if B[e] and not S[e]]
        deleted = [e for e in edges if S[e] and not B[e]]
        cert = certificate(B)
        assert len(added) <= k and cert == (0,0,0)
        print("K49 HIT; add =",added,"delete =",deleted,"certificate =",cert,flush=True)
        break
sat.delete()
card.delete()
```
