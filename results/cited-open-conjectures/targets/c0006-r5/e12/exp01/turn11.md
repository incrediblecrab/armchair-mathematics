```python
from collections import Counter, defaultdict
from itertools import combinations
from threading import Timer
from time import monotonic
import numpy as np
from pysat.card import ITotalizer
from pysat.solvers import Solver

start = monotonic()
N = 39
E = list(combinations(range(N), 2))
mid = [(i,j) for i,j in E if 0 < i < j < 38]
eid = {ij:k+1 for k,ij in enumerate(E)}
T = {1:[11,35,37,39],2:[8,9,10],3:[9,10],4:[7,8,9,35,37,39],
     5:[7,8,9,10,35,37,39],6:[8,9,10,11,35,37,39],8:[14],9:[14],
     30:[35,36],31:[35,38],32:[35,37,38],33:[35,37],34:[35,37,39]}
g = np.zeros((N,N),dtype=bool)
for i,j in E:
    g[i,j] = (j-i>=6) ^ (j+1 in T.get(i+1,()))

def scores(R,B):
    A = B
    for s in range(3,8):
        H = np.zeros_like(A)
        if s%2: H[:-1] = np.logical_or.accumulate(A[:0:-1],axis=0)[::-1]
        else: H[:,1:] = np.logical_or.accumulate(A[:,:-1],axis=1)
        A = B & H
        if s==5: D = A.any(axis=1)
        if s==6: F = A.any(axis=0)
    P = (R@R)@(R@R)
    Q = P@R
    if A.any() or ((Q@R)&R).any(): return None,None
    x = int((Q & F[:,None] & F).sum())
    ar = np.arange(37)
    vals = []
    for b in [-1,*map(int,np.flatnonzero(D))]:
        Y = D if b<0 else (ar<b) | ((ar>b)&D)
        y = int((Q & Y[:,None] & Y).sum())
        xy = int((P & F[:,None] & Y).sum()) if b>=0 else 0
        vals.append((x+y+xy,b+1,(x,y,xy)))
    return min(vals),min((v for v in vals if v[2][:2]==(0,0)),default=None)

R = g[1:38,1:38].copy()
B = np.triu(~R,1)
joint,compatible = scores(R,B)
print("baseline unrestricted vs both-one-end scores (score,b,parts)",joint,compatible,flush=True)
assert compatible[0]==10
live = []
flips = Counter()
for i,j in combinations(range(37),2):
    old,new = (R,B) if R[i,j] else (B,R)
    old[i,j] = False
    z,_ = scores(R,B)
    new[i,j] = True
    f,_ = scores(R,B)
    new[i,j] = False
    old[i,j] = True
    flips[None if f is None else f[0]] += 1
    if z is not None and z[0]==0:
        live.append(((i+1,j+1),"red" if old is R else "blue",z[1],f))
print("all single-edge erasures admitting extension: (middle edge, old colour, b, result after flip)",
      live,"actual flip score histogram",dict(flips),flush=True)

# For each septuple with exactly one wrong-colour edge relative to a
# forbidden pattern, changing that edge forces at least one other edge of
# the pattern to change. Grow repair neighbourhoods by this implication.
rp = ((0,1),(1,2),(2,3),(3,4),(4,5),(5,6),(0,6))
bp = ((0,6),(1,6),(1,5),(2,5),(2,4),(3,4))
followers = defaultdict(set)
trigger_count = Counter()
nearclauses = []
initial = []
total = red = blue = 0
for span in range(6,N):
    inn = np.array(list(combinations(range(1,span),5)),dtype=np.int16)
    for a in range(N-span):
        h = a+span
        v = [a,*[inn[:,i]+a for i in range(5)],h]
        total += len(inn)
        for isred,pat in ((True,rp),(False,bp)):
            miss = np.zeros(len(inn),dtype=np.uint8)
            for i,j in pat:
                c = g[v[i],v[j]]
                miss += ~c if isred else c
            for row in np.flatnonzero(miss<=1):
                u = (a,*map(int,inn[row]+a),h)
                ed = [(u[i],u[j]) for i,j in pat]
                nearclauses.append([(-1 if isred else 1)*eid[e] for e in ed])
                if miss[row]:
                    bad = next(e for e in ed if bool(g[e])!=isred)
                    followers[bad].update(e for e in ed if e!=bad)
                    trigger_count[bad] += 1
                else:
                    red += isred
                    blue += not isred
                    initial.append((u,ed))
assert (total,red,blue)==(15380937,0,1)
u,ap = initial[0]
print("unique AP set",tuple(i+1 for i in u),"blue clique",not any(g[e] for e in combinations(u,2)),
      "new red cycles if its edges are individually flipped",
      [(tuple(i+1 for i in e),trigger_count[e]) for e in ap],flush=True)

C = list(nearclauses)
top = len(E)
def new():
    global top
    top += 1
    return top

# Exact hard constraints. Red paths have three edges on each side of the
# central vertex of MC7. Blue paths alternate removal of an outside vertex.
P = eid
for length in (2,3):
    Q = {}
    for i,j in E:
        if j-i<length: continue
        z = Q[i,j] = new()
        C.extend([[-P[i,k],-eid[k,j],z] for k in range(i+length-1,j)])
    P = Q
for i,j in E:
    for k in range(i+3,j-2):
        C.append([-eid[i,j],-P[i,k],-P[k,j]])

A = {ij:-v for ij,v in eid.items()}
for s in range(3,8):
    H = {}
    for t in range(N):
        seq = ([(i,t) for i in range(t-1,-1,-1)] if s%2 else
               [(t,j) for j in range(t+1,N)])
        acc = None
        for ij in seq:
            if acc is not None:
                if s==7: C.append([-acc,eid[ij]])
                else:
                    z = H[ij] = new()
                    C.append([-acc,eid[ij],z])
            if ij in A:
                if acc is None: acc=A[ij]
                else:
                    z=new()
                    C.extend([[-acc,z],[-A[ij],z]])
                    acc=z
    A=H

base = {e:eid[e] if g[e] else -eid[e] for e in E}
with ITotalizer(lits=[-base[e] for e in mid],ubound=32,top_id=top) as ct:
    C.extend(ct.cnf.clauses)
    radius = ct.rhs[:]

def verify(model):
    h = [[False]*N for _ in range(N)]
    for i,j in E: h[i][j] = model[eid[i,j]-1]>0
    print("candidate toggles from red iff j-i>=6",
          {i+1:l for i in range(N) if (l:=[j+1 for j in range(i+1,N)
                                              if h[i][j]!=(j-i>=6)])},flush=True)
    total=red=blue=0
    for a,b,c,d,e,f,j in combinations(range(N),7):
        total+=1
        red+=h[a][b] and h[b][c] and h[c][d] and h[d][e] and h[e][f] and h[f][j] and h[a][j]
        blue+=not (h[a][j] or h[b][j] or h[b][f] or h[c][f] or h[c][e] or h[d][e])
    print("red edges; septuples/MC7/AP7",sum(map(sum,h)),total,red,blue,flush=True)
    assert (total,red,blue)==(15380937,0,0)

with Solver(name="g4",bootstrap_with=C) as sl:
    sl.set_phases(list(base.values()))
    def solve(ass,secs):
        secs=min(secs,start+250-monotonic())
        if secs<.05: return None
        timer=Timer(secs,sl.interrupt)
        timer.start()
        try: ok=sl.solve_limited(assumptions=ass,expect_interrupt=True)
        finally:
            timer.cancel()
            timer.join()
            sl.clear_interrupt()
        if ok: verify(sl.get_model())
        return ok

    reached=set(ap)
    seen=set()
    found=False
    for depth in range(6):
        free=frozenset(reached.intersection(mid))
        if free not in seen:
            seen.add(free)
            ok=solve([base[e] for e in mid if e not in free],8)
            print("repair depth",depth,"free middle edges",len(free),
                  "plus all endpoints; unrestricted within family",ok,flush=True)
            if ok: found=True;break
        nxt=reached.union(*(followers[e] for e in reached))
        if nxt==reached: break
        reached=nxt

    # Disjoint cases: first changed edge of the original AP7. Every avoider
    # belongs to one case, even if the remaining endpoint edges change freely.
    ap=sorted(ap,key=lambda e:(trigger_count[e],e))
    parts=[[-base[e],*[base[q] for q in ap[:k]]] for k,e in enumerate(ap)]
    lb=[0]*len(parts)
    for d,sec in [(4,1),(8,2),(12,4),(16,5),(20,6),(24,7),(32,8)]:
        if found or monotonic()-start>=249: break
        outcomes=[]
        for k,part in enumerate(parts):
            ok=solve([-radius[d],*part],sec)
            outcomes.append(ok)
            if ok is False: lb[k]=d
            if ok: found=True;break
        print("all-middle Hamming radius",d,"results in first-changed-edge order",outcomes,flush=True)
    print("no-avoider middle radii by first changed AP edge in [39]",
          [(tuple(i+1 for i in e),d) for e,d in zip(ap,lb)],
          "common excluded radius",min(lb),flush=True)
```
