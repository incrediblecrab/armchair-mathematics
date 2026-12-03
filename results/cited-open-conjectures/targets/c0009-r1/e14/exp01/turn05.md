```python
import bisect
import random
import time
from functools import lru_cache
from itertools import combinations
from threading import Timer

import numpy as np
from pysat.solvers import Solver

start = time.monotonic()
deadline = start + 279
rng = random.Random(490512)
blocks = [
    [512,928,1023,512,1023,512,1023,1023,1023],
    [1 << i for i in range(10)],
    [0,3,11,131,15,31,191,511,95,511,1023],
    [0,3,31,95] + [511]*6,
    [511,511,0,511,511,0,511,95,0],
]
off = np.cumsum([0]+list(map(len,blocks))).tolist()
n = off[-1]
U = np.triu(np.ones((n,n),dtype=np.int64),1)
S = U.copy()
P = None
for s,A in enumerate(blocks):
    S[off[s]:off[s+1],off[s]:off[s+1]] = 0
    if s < 4:
        M = np.array([[(x&y)==(y if s==0 else x) for y in blocks[s+1]]
                      for x in A],dtype=np.int64)
        S[off[s]:off[s+1],off[s+1]:off[s+2]] = M
        P = M if P is None else P@M
S[:off[1],off[4]:] = P==0

edges = list(combinations(range(n),2))
E = [[0]*n for _ in range(n)]
for v,(i,j) in enumerate(edges,1):
    E[i][j] = v
seed = [False]+[bool(S[e]) for e in edges]
red = [v for v in range(1,len(seed)) if not seed[v]]
blue = [v for v in range(1,len(seed)) if seed[v]]
sat = Solver(name='g4')
put = sat.add_clause
top = len(edges)
def fresh():
    global top
    top += 1
    return top

def matrix():
    return [[0]*n for _ in range(n)]

inside = {}
for m in range(2,12):
    l,h = matrix(),matrix()
    for i,j in edges:
        if j-i+1<m:
            continue
        x = E[i][j]
        l[i][j],h[i][j] = fresh(),fresh()
        put([x,l[i][j]] if m==2 else [x,-inside[m-1][1][i+1][j],l[i][j]])
        put([x,h[i][j]] if m==2 else [x,-inside[m-1][0][i][j-1],h[i][j]])
    for i,j in edges:
        if j-i+1>m:
            put([-l[i][j-1],l[i][j]])
            put([-h[i+1][j],h[i][j]])
    inside[m] = l,h
for i,j in edges:
    if j-i+1>=12:
        put([E[i][j],-inside[11][1][i+1][j]])
        put([E[i][j],-inside[11][0][i][j-1]])

# Also propagate from the outer end. A prefix ending upwards at j
# has its penultimate vertex <= i; downwards at i it is >= j.
for m in range(2,8):
    up,dn = matrix(),matrix()
    for i,j in edges:
        x = E[i][j]
        up[i][j],dn[i][j] = fresh(),fresh()
        if m==2:
            put([x,up[i][j]])
            put([x,dn[i][j]])
        else:
            if j+1<n:
                put([x,-prev_dn[i][j+1],up[i][j]])
            if i:
                put([x,-prev_up[i-1][j],dn[i][j]])
    for i,j in edges:
        if i:
            put([-up[i-1][j],up[i][j]])
        if j+1<n:
            put([-dn[i][j+1],dn[i][j]])
        q = 12-m
        if j-i>=q:
            if j+1<n:
                put([-dn[i][j+1],E[i][j],-inside[q][1][i+1][j]])
            if i:
                put([-up[i-1][j],E[i][j],-inside[q][0][i][j-1]])
    prev_up,prev_dn = up,dn

T = matrix()
for i,j in edges:
    if j-i>=2:
        T[i][j] = fresh()
        for v in range(i+1,j):
            put([-E[i][v],-E[v][j],T[i][j]])
for i,j in edges:
    for v in range(i+2,j-1):
        put([-T[i][v],-T[v][j],-E[i][j]])

# Bidirectional unary counters: positive packing bounds and negative
# budget bounds both propagate. Entries represent "at least t".
cap = 24
def merge(A,B,C=None):
    if C is None:
        C = [0]+[fresh() for _ in range(min(cap+1,len(A)+len(B)-2))]
    for a in range(len(A)):
        for b in range(min(len(B),len(C)-a)):
            t = a+b
            if t:
                put(([-A[a]] if a else [])+([-B[b]] if b else [])+[C[t]])
            if t+1<len(C):
                put(([A[a+1]] if a+1<len(A) else [])+
                    ([B[b+1]] if b+1<len(B) else [])+[-C[t+1]])
    return C

def tree(V):
    if len(V)==1:
        return [0,V[0]]
    m=len(V)//2
    return merge(tree(V[:m]),tree(V[m:]))

group = {v:1 if edges[v-1][1]<off[2] else
           2 if edges[v-1][0]>=off[3] else 4 for v in red}
rhs = {g:tree([v for v in red if group[v]==g]) for g in (1,2,4)}
for g,a,b in [(3,1,2),(5,1,4),(6,2,4),(7,3,4)]:
    rhs[g] = merge(rhs[a],rhs[b])
merge(rhs[1],rhs[6],rhs[7])
merge(rhs[2],rhs[5],rhs[7])
for row in rhs.values():
    for a,b in zip(row[1:],row[2:]):
        put([-b,a])

def dp(R):
    A,D = [None,None,R],[None,None,R]
    for m in range(3,13):
        l,h = A[-1],D[-1]
        A.append(R*(h[::-1].cumsum(axis=0)[::-1]-h))
        D.append(R*(l.cumsum(axis=1)-l))
    return A,D

R = U-S
gm = {g:sum(1<<v for v in red if group[v]&g) for g in range(1,8)}
pure = set()
best_for = {}
cuts = 0
for f in [0]+blue:
    if f:
        R[edges[f-1]] = 1
    A,D = dp(R)
    cum = np.cumsum(np.concatenate((A[12].ravel(),D[12].ravel()))).tolist()
    total = cum[-1]
    masks = set(pure)
    if not f or total>4:
        A = [None,None]+[x.tolist() for x in A[2:]]
        D = [None,None]+[x.tolist() for x in D[2:]]
        for rank in (range(total) if total<=260 else rng.sample(range(total),260)):
            pos = bisect.bisect_right(cum,rank)
            idx = rank-(cum[pos-1] if pos else 0)
            h,ij = divmod(pos,n*n)
            i,j = divmod(ij,n)
            cl = [E[i][j]]
            for m in range(12,2,-1):
                for t in range(i+1,j):
                    z = A[m-1][i][t] if h else D[m-1][t][j]
                    if idx<z:
                        break
                    idx -= z
                else:
                    raise AssertionError("path unranking")
                if h:
                    j=t
                else:
                    i=t
                h=1-h
                cl.append(E[i][j])
            mask = sum(1<<v for v in cl if not seed[v])
            if mask not in masks:
                put(cl)
                cuts += 1
                masks.add(mask)
    if not f:
        pure = masks.copy()
        assert len(pure)==4
    bounds = [0]*8
    for g in range(1,8):
        local = sorted(m for m in masks if not m & ~gm[g])
        for trial in range(12 if len(local)>6 else 2):
            if trial:
                rng.shuffle(local)
            used = k = 0
            for m in local:
                if not used&m:
                    k+=1
                    used|=m
            bounds[g] = max(bounds[g],k)
        if bounds[g]:
            put(([f] if f else [])+[rhs[g][bounds[g]]])
    best_for[f] = bounds
    if f:
        R[edges[f-1]] = 0

need = {v:[0]*8 for v in red}
near = 0
for a,b,c,d,e in combinations(range(n),5):
    C = (E[a][b],E[b][c],E[c][d],E[d][e],E[a][e])
    if sum(seed[v] for v in C)==4:
        put([-v for v in C])
        near+=1
        x = next(v for v in C if not seed[v])
        bs = [best_for[v] for v in C if v!=x]
        for g in range(1,8):
            need[x][g] = max(need[x][g],min(z[g] for z in bs))
for v,bs in need.items():
    for g in range(1,8):
        if bs[g]:
            put([-v,rhs[g][bs[g]]])

def certify(model,k):
    yes = {v for v in model if v>0}
    B = np.zeros_like(S)
    for v,e in enumerate(edges,1):
        B[e] = v in yes
    @lru_cache(None)
    def paths(i,j,m,h):
        if j-i+1<m or B[i,j]:
            return 0
        if m==2:
            return 1
        if h:
            return sum(paths(i,t,m-1,0) for t in range(i+1,j))
        return sum(paths(t,j,m-1,1) for t in range(i+1,j))
    cert = tuple(sum(paths(i,j,12,h) for i,j in edges) for h in (0,1))
    cert += (int((B*np.linalg.matrix_power(B,4)).sum()),)
    plus = [e for e in edges if B[e] and not S[e]]
    minus = [e for e in edges if S[e] and not B[e]]
    assert len(plus)<=k and cert==(0,0,0)
    print("HIT K49: add",plus,"delete",minus,"independent certificate",cert,flush=True)

# The preceding unrestricted cap-12 UNSAT run permits this lower bound.
put([rhs[7][13]])
print("setup seconds",round(time.monotonic()-start,2),"red/blue direct cuts",cuts,near,
      "budget groups",[(g,sum(x==g for x in group.values())) for g in (1,2,4)],flush=True)
sat.set_phases([v if seed[v] else -v for v in range(1,len(seed))])
frontier = []
def covered(p):
    return any(all(a<=b for a,b in zip(p,q)) for q in frontier)
def record(q):
    global frontier
    if not covered(q):
        frontier = [p for p in frontier if not all(a<=b for a,b in zip(p,q))]
        frontier.append(q)

timer = Timer(max(0.01,deadline-time.monotonic()),sat.interrupt)
timer.daemon = True
timer.start()
try:
    hit = False
    for k in range(13,cap+1):
        triples = [(l,r,k-l-r) for l in range(k+1) for r in range(k-l+1)]
        rng.shuffle(triples)
        budgets = (750,3500,20000,120000,10000000)
        for conflicts in budgets:
            if hit or time.monotonic()>=deadline:
                break
            for p in triples:
                if covered(p):
                    continue
                if time.monotonic()>=deadline:
                    break
                ass = [-rhs[g][z+1] for g,z in zip((1,2,4),p)]
                sat.conf_budget(conflicts)
                ans = sat.solve_limited(assumptions=ass,expect_interrupt=True)
                if ans is True:
                    certify(sat.get_model(),k)
                    hit = True
                    break
                if ans is False:
                    core = set(sat.get_core() or [])
                    assert core<=set(ass)
                    record(tuple(z if a in core else cap for z,a in zip(p,ass)))
                    put([-v for v in core])
            done = sum(covered(p) for p in triples)
            print("cap",k,"covered cost allocations",done,"/",len(triples),
                  "per-call conflict limit",conflicts,"elapsed",round(time.monotonic()-start,2),
                  flush=True)
            if done==len(triples):
                # Any coloring with <= k additions fits in some such box.
                put([rhs[7][k+1]])
                print("cap",k,"UNSAT, all deletions unrestricted",flush=True)
                break
        if hit or not all(covered(p) for p in triples):
            if not hit:
                print("unresolved (left,right,other) cap boxes:",
                      [p for p in sorted(triples) if not covered(p)],flush=True)
            break
finally:
    timer.cancel()
    timer.join()
    sat.delete()
```
