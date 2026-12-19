```python
from itertools import product, combinations
from collections import Counter, deque
from functools import lru_cache
from time import monotonic
import random
from pysat.solvers import Minisat22

rim=([(x,0) for x in range(4)]+[(4,y) for y in range(4)]
     +[(x,4) for x in range(4,0,-1)]+[(0,y) for y in range(4,0,-1)])
M=[frozenset((i+s)%16 for i in b) for b in [(0,5,10,12,14),(0,5,7,12,14)] for s in range(16)]
T=[frozenset(rim[i] for i in m) for m in M]
rx=[M.index(frozenset((4-i)%16 for i in m)) for m in M]
ry=[M.index(frozenset((12-i)%16 for i in m)) for m in M]
def shift(i,s): return 16*(i//16)+(i+s)%16
def canon(a):
    choices=[]
    for b in (a,tuple(tuple(rx[i] for i in c) for c in reversed(a))):
        for d in (b,tuple(tuple(ry[i] for i in reversed(c)) for c in b)):
            choices.extend(d[i:]+d[:i] for i in range(len(d)))
    return min(choices)

# Stronger than a weight test: can one pair of fixed alternating vertical
# seams accommodate arbitrary stacks of these tiles on every even cylinder?
# Corner colors around a tile: 01,02,04,03; bottom = twist(top).
K=[frozenset(p) for p in combinations(range(5),2)]
N=[sum(1<<j for j,v in enumerate(K) if not u&v) for u in K]
def twist(i):
    f=(0,3,4,1,2)
    return K.index(frozenset(f[j] for j in K[i]))
def paths(start,end):
    partial=[(start,)]
    for _ in range(4):
        partial=[p+(j,) for p in partial for j in range(10) if N[p[-1]]>>j&1]
    return [p for p in partial if p[-1]==end]
L=paths(0,twist(0)); R=paths(1,twist(1)); H=paths(0,1)
assert len(L)==len(R)==len(H)==9
def relations(l,r):
    rel=[[0]*len(H) for _ in M]
    for i,top in enumerate(H):
        for j,bot0 in enumerate(H):
            bot=tuple(map(twist,bot0))
            boundary=top[:4]+r[:4]+bot[:0:-1]+l[:0:-1]
            for k,m in enumerate(M):
                mask=1023
                for t in m: mask &= N[boundary[t]]
                if mask: rel[k][i]|=1<<j
    return rel

# Within two vertically adjacent tiles, a 5-cycle with two hubs is exactly
# two spokes to a common terminal plus two spokes whose terminals are adjacent.
def compatible(i,j):
    u=T[i]; v={(x,y+4) for x,y in T[j]}
    if not u&v: return True
    for x,y in u:
        for xx,yy in v:
            if abs(xx-x)+abs(yy-y)==1: return False
    return True
allow=[tuple(j for j in range(32) if compatible(i,j)) for i in range(32)]
def guarantee(rel,filter5):
    @lru_cache(None)
    def advance(s,k):
        v=0
        while s:
            b=s&-s; s-=b; v|=rel[k][b.bit_length()-1]
        return v
    todo=deque([(511,-1,0)]); seen={(511,-1)}
    while todo:
        s,last,d=todo.popleft()
        for k in (range(32) if last<0 or not filter5 else allow[last]):
            v=advance(s,k)
            if not v: return d+1
            q=(v,k if filter5 else -1)
            if q not in seen: seen.add(q); todo.append((*q,d+1))
    return 1000000
for filt in (False,True):
    hist=Counter(); best=None
    for l,r in product(L,R):
        d=guarantee(relations(l,r),filt); hist[d]+=1
        if best is None or d>best[0]: best=(d,l,r)
    print("first failing height (1000000=infinite), filter5",filt,dict(hist),
          "best seam pair",best,flush=True)

# Now allow seams to adapt to the actual motif. Close a period once, or
# glue two- and three-repeat cylinders along the full seam to cover all r>=2.
def graph(a,repeats):
    h=len(a[0]); n=0; ids={}; E=set(); roots=[]
    def v(q,x,y):
        nonlocal n
        k=(q if x else 0,x,y)
        if k not in ids: ids[k]=n; n+=1
        return ids[k]
    def e(u,v): E.add((min(u,v),max(u,v)))
    for q,r in enumerate(repeats,1):
        C=len(a)*r; width=4*C
        for c in range(C):
            X=4*c
            for y in range(4*h): e(v(q,X,y),v(q,X,y+1))
            for y in range(0,4*h+1,4):
                for i in range(4): e(v(q,X+i,y),v(q,(X+i+1)%width,y))
            for j,k in enumerate(a[c%len(a)]):
                hub=v(q,X+2,4*j+2)
                if c<len(a): roots.append(hub)
                for x,y in T[k]: e(hub,v(q,(X+x)%width,4*j+y))
    return n,E,roots,(ids[0,0,0],ids[0,0,1])
def oddg(data):
    n,E,roots,_=data
    adj=[[] for _ in range(n)]
    for u,v in E: adj[u].append(v); adj[v].append(u)
    best=9
    for h in roots:
        layer={h}
        for d in range(1,best):
            layer={v for u in layer for v in adj[u]}
            if d%2 and h in layer:
                best=d; break
    assert best in (3,5,7)
    return best
def color(data,pet=False,budget=1800):
    n,E,_,(a,b)=data
    def V(u,i): return 5*u+i+1
    cnf=[]
    for u in range(n):
        X=[V(u,i) for i in range(5)]
        if pet:
            cnf.extend([x for x in X if x!=y] for y in X)
            cnf.extend([-u,-v,-w] for u,v,w in combinations(X,3))
        else:
            cnf.append(X); cnf.extend([-u,-v] for u,v in combinations(X,2))
    for u,v in E:
        if pet: cnf.extend([-V(u,i),-V(v,i)] for i in range(5))
        else: cnf.extend([-V(u,i),V(v,(i-1)%5),V(v,(i+1)%5)] for i in range(5))
    cnf.extend([[V(a,0)],[V(a,1)],[V(b,2)],[V(b,3)]] if pet else [[V(a,0)],[V(b,1)]])
    with Minisat22(bootstrap_with=cnf) as s:
        s.conf_budget(budget); res=s.solve_limited()
        if not res: return res
        m=set(s.get_model())
    masks=[]
    for u in range(n):
        ix=[i for i in range(5) if V(u,i) in m]
        masks.append(sum(1<<j for j in (ix if pet else [ix[0],(ix[0]+2)%5])))
    assert all(t.bit_count()==2 for t in masks) and all(not masks[u]&masks[v] for u,v in E)
    return True

rng=random.Random(31047)
groups=[(1,(0,0,0)),(2,(8,8,8)),(2,(0,8,0)),(2,(0,0,8)),
        (4,(4,4,4)),(4,(4,-4,4)),(4,(0,4,-4))]
# Exhaustive canonical lists; a fixed random ordering gives an unbiased
# partial sweep if the time cap is reached.
pools=[]
for p,ds in groups:
    pool=sorted({canon(tuple(tuple(shift(i,z*d) for i,d in zip(iii,ds))
                             for z in range(p))) for iii in product(range(32),repeat=3)})
    rng.shuffle(pool); pools.append(pool)
print("three-row pool sizes",list(map(len,pools)),flush=True)
stats=[Counter() for g in groups]; pending=[]
start=monotonic()
for idx in range(max(map(len,pools))):
    if monotonic()-start>210: break
    for (p,ds),pool,st in zip(groups,pools,stats):
        if idx>=len(pool): continue
        a=pool[idx]; st["seen"]+=1
        large=graph(a,((3+p-1)//p,))
        if oddg(large)<7:
            st["all_ineligible"]+=1; continue
        short=graph(a,(1,)); g1=oddg(short)
        if g1!=3 and color(short):
            st["r1_C5"]+=1; continue
        if g1!=3 and color(short,True):
            st["r1_Petersen"]+=1; continue
        glued=graph(a,(2,3))
        solved=False
        for pet in (False,True):
            if color(glued,pet):
                st["r23_"+("Petersen" if pet else "C5")]+=1; solved=True; break
        if not solved or g1==7:
            pending.append((p,ds,a,g1,solved)); st["partly_unresolved"]+=1
for key,st in zip(groups,stats): print("height3",key,dict(st))
print("unresolved examples",pending[:8],"sweep seconds",round(monotonic()-start,1),flush=True)
```
