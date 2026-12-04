```python
from collections import Counter
from itertools import combinations
from math import comb
from threading import Timer
from time import monotonic
import random

import numpy as np
from pysat.card import ITotalizer
from pysat.solvers import Solver

start = monotonic()
rng = random.Random(41303)
N, n = 39, 37
T = {1:[7,8,9,10,11], 2:[7,37,38], 3:[7,8,37,38], 4:[10],
     5:[7,8,9,10,37,38], 6:[8,9,10,11,37,38], 32:[37,39],
     33:[37,38,39], 34:[37,38]}
edges = list(combinations(range(N),2))
mid = list(combinations(range(1,38),2))
base = np.zeros((N,N),dtype=bool)
for i,j in edges:
    base[i,j] = (j-i>=6) ^ (j+1 in T.get(i+1,()))

def canonical(g):
    r = g[1:38,1:38]
    B = np.triu(~r,1)
    A = B
    for s in range(3,8):
        H = np.zeros_like(A)
        if s%2:
            H[:-1] = np.logical_or.accumulate(A[:0:-1],axis=0)[::-1]
        else:
            H[:,1:] = np.logical_or.accumulate(A[:,:-1],axis=1)
        A = B & H
        if s==5: D = A.any(axis=1)
        if s==6: F = A.any(axis=0)
    p4edges = (r@r)@(r@r)
    p5edges = p4edges@r
    assert not A.any() and not ((p5edges@r)&r).any()
    x = int((p5edges & F[:,None] & F).sum())
    ar = np.arange(n)
    ans = None
    for b in [-1,*map(int,np.flatnonzero(D))]:
        Y = D if b<0 else (ar<b) | ((ar>b)&D)
        y = int((p5edges & Y[:,None] & Y).sum())
        xy = int((p4edges & F[:,None] & Y).sum()) if b>=0 else 0
        if ans is None or x+y+xy < ans[0]:
            h = np.zeros_like(g)
            h[1:38,1:38],h[0,1:38],h[1:38,38],h[0,38] = r,F,Y,b>=0
            ans = (x+y+xy,b,(x,y,xy),h)
    return ans

best,b,parts,champ = canonical(base)
assert best==3 and np.array_equal(base,champ)
print("starting score, first blue neighbour in [37], (x,y,xy) conflicts:",
      best,b+1,parts,flush=True)

ev = {ij:t+1 for t,ij in enumerate(edges)}
top = len(ev)
def new():
    global top
    top += 1
    return top

C = []
soft = {}
P = {ij:ev[ij] for ij in mid}
for s in range(3,8):
    Q = {}
    for i in range(1,38):
        for j in range(i+s-1,38):
            v = new() if s<7 else -ev[i,j]
            Q[i,j] = v
            for h in range(i+s-2,j):
                C.append([-P[i,h],-ev[h,j],v])
            if s==5:
                z = soft["xy",i,j] = new()
                C.append([-v,-ev[0,i],-ev[j,38],-ev[0,38],z])
            if s==6:
                for typ,a,c in [("x",ev[0,i],ev[0,j]),("y",ev[i,38],ev[j,38])]:
                    z = soft[typ,i,j] = new()
                    C.append([-v,-a,-c,z])
    P = Q

A = {ij:-v for ij,v in ev.items()}
for s in range(3,8):
    H = {}
    for k in range(N):
        seq = ([(i,k) for i in range(k-1,-1,-1)] if s%2
               else [(k,j) for j in range(k+1,N)])
        acc = None
        for ij in seq:
            if acc is not None:
                if s==7:
                    C.append([-acc,ev[ij]])
                else:
                    v = H[ij] = new()
                    C.append([-acc,ev[ij],v])
            if ij in A:
                if acc is None:
                    acc = A[ij]
                else:
                    w = new()
                    C.extend([[-acc,w],[-A[ij],w]])
                    acc = w
    A = H

# Add direct forbidden-copy clauses that are violated or one recolouring
# from violation at the incumbent. They are redundant, not assumptions.
redpat = [(0,1),(1,2),(2,3),(3,4),(4,5),(5,6),(0,6)]
bluepat = [(0,6),(1,6),(1,5),(2,5),(2,4),(3,4)]
extra = Counter()
initial_red = []
for span in range(6,N):
    inner = np.array(list(combinations(range(1,span),5)),dtype=np.int16)
    for a in range(N-span):
        h = a+span
        vv = [a,*[inner[:,k]+a for k in range(5)],h]
        for typ,pat in [("red",redpat),("blue",bluepat)]:
            miss = np.zeros(len(inner),dtype=np.uint8)
            for i,j in pat:
                c = base[vv[i],vv[j]]
                miss += ~c if typ=="red" else c
            for row in np.flatnonzero(miss<=1):
                u = (a,*map(int,inner[row]+a),h)
                vs = [ev[u[i],u[j]] for i,j in pat]
                if typ=="blue":
                    C.append(vs)
                else:
                    clause = [-v for v in vs]
                    if a==0 and h==38: clause.append(soft["xy",u[1],u[5]])
                    elif a==0: clause.append(soft["x",u[1],h])
                    elif h==38: clause.append(soft["y",a,u[5]])
                    C.append(clause)
                    if miss[row]==0: initial_red.append(tuple(i+1 for i in u))
                extra[typ,int(miss[row])] += 1
print("starting red septuples",initial_red,"direct cuts",dict(extra),flush=True)

with ITotalizer(lits=list(soft.values()),ubound=2,top_id=top) as t:
    C.extend(t.cnf.clauses)
    cap = t.rhs[:]
    top = t.top_id
ref = {ev[ij]:(ev[ij] if base[ij] else -ev[ij]) for ij in mid}
with ITotalizer(lits=[-l for l in ref.values()],ubound=32,top_id=top) as t:
    C.extend(t.cnf.clauses)
    radius = t.rhs[:]
slv = Solver(name="g4",bootstrap_with=C)
def setphase(g):
    slv.set_phases([v if g[ij] else -v for ij,v in ev.items()])
setphase(base)
print("SAT size",slv.nof_vars(),len(C),"setup seconds",round(monotonic()-start,1),flush=True)

def query(q,ass,sec):
    global best,champ,b,parts
    slv.clear_interrupt()
    timer = Timer(sec,slv.interrupt)
    timer.start()
    try:
        ok = slv.solve_limited(assumptions=[-cap[q],*ass],expect_interrupt=True)
    finally:
        timer.cancel()
        timer.join()
        slv.clear_interrupt()
    if ok is False:
        return ok,set(slv.get_core() or [])
    if ok is True:
        model = slv.get_model()
        g = np.zeros_like(base)
        for ij in mid: g[ij] = model[ev[ij]-1]>0
        score,nb,nparts,h = canonical(g)
        assert score<=q
        if score<best:
            best,b,parts,champ = score,nb,nparts,h
            setphase(champ)
            print("improved score",score,"parts",parts,"middle distance",
                  int(np.count_nonzero(champ[1:38,1:38]^base[1:38,1:38])),flush=True)
    return ok,set()

# These are balls in ALL 666 middle edges. No endpoint edge is fixed.
radii = [2,3,4,5,6,8,10,12,16,24,32]
boundary = {0:0,1:0,2:0}
for rd in radii:
    if best==0 or monotonic()-start>=122: break
    for q in reversed(range(min(best,3))):
        if boundary[q]>=rd: continue
        left = 123-(monotonic()-start)
        if left<=0: break
        ok,_ = query(q,[-radius[rd]],min(left,5 if rd<=8 else 9))
        print("radius",rd,"cap",q,"result",ok,flush=True)
        if ok is False:
            for p in range(q+1): boundary[p]=max(boundary[p],rd)
            break
        if best==0: break
print("certified radii with no extension at score caps 0,1,2:",boundary,flush=True)

# Relax geometrically correlated edge sets, expanding on UNSAT cores.
# In particular, allow coordinated diagonal changes throughout the middle,
# which small unions of stars miss.
tally = Counter()
attempt = 0
while best and monotonic()-start<246:
    center = champ
    keep = {}
    kind = attempt%6
    width = rng.randrange(3,11)
    u = rng.randrange(1,30)
    p = rng.random()*.55+.15
    for i,j in mid:
        d = j-i
        if kind==0: free = d<=width or d>=36-width
        elif kind==1: free = abs(d-6)<=width//2 or (i<width and j>37-width)
        elif kind==2: free = i<width or j>37-width or abs(d-6)<=1
        elif kind==3: free = (u<=i<u+width or u<=j<u+width) or (i<=6 and j>=30)
        elif kind==4: free = rng.random()<p
        else: free = (d<=10 or d>=28) and rng.random()<.78
        if not free:
            v = ev[i,j]
            keep[v] = v if center[i,j] else -v
    attempt += 1
    for step in range(14):
        left = 247-(monotonic()-start)
        if left<.05 or best==0: break
        q = best-1 if attempt%4 else 0
        ok,core = query(q,list(keep.values()),min(left,2.5))
        tally[kind,str(ok)] += 1
        if ok is not False: break
        choices = list(sorted(abs(v) for v in core if abs(v) in keep))
        if not choices:
            print("GLOBAL UNSAT at score cap",q,flush=True)
            if q==best-1 or q==0:
                attempt = -1
                break
        else:
            for v in rng.sample(choices,min(len(choices),max(2,len(choices)//5))):
                del keep[v]
    if attempt==-1: break
slv.delete()
print("core-guided search",attempt,dict(tally),"best",best,parts,flush=True)

g = champ.tolist()
print("full [39] toggles from red iff j-i>=6:",
      {i+1:l for i in range(N) if (l:=[j+1 for j in range(i+1,N)
                                        if g[i][j]!=(j-i>=6)])},flush=True)
total=red=blue=0
examples=[]
for a,b0,c,d,e,f,h in combinations(range(N),7):
    total+=1
    if g[a][b0] and g[b0][c] and g[c][d] and g[d][e] and g[e][f] and g[f][h] and g[a][h]:
        red+=1
        if len(examples)<10: examples.append(tuple(i+1 for i in (a,b0,c,d,e,f,h)))
    blue+=not (g[a][h] or g[b0][h] or g[b0][f] or g[c][f] or g[c][e] or g[d][e])
print("red edges; septuples, MC7, AP7; first red copies:",
      sum(map(sum,g)),total,red,blue,examples)
assert total==comb(39,7) and blue==0 and (red==0)==(best==0)
```
