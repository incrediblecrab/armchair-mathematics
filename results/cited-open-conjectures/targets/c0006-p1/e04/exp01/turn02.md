```python
from itertools import combinations, pairwise
from threading import Timer
from time import monotonic
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Glucose4, Minisat22

V = tuple(range(1, 22))
E = list(combinations(V, 2))
pool = IDPool()
X = {e: pool.id(('red', e)) for e in E}
D = {e: pool.id(('forward', e)) for e in E}
def edge(i,j):
    return (i,j) if i<j else (j,i)
def red(i,j):
    return X[edge(i,j)]
def direction(i,j):
    return D[i,j] if i<j else -D[j,i]

F = []
def atmost(xs, k):
    if len(xs)>k:
        F.extend(CardEnc.atmost(lits=xs, bound=k, vpool=pool,
                                encoding=EncType.seqcounter).clauses)

# D_ij selects the arc j -> i in which all common red neighbours
# must lie. Commons on opposite arcs give exactly a red MC4.
for i,j,k in combinations(V,3):
    a,b,c = red(i,j),red(j,k),red(i,k)
    F.extend([[-a,-b,-D[i,k]], [-a,-c,D[j,k]], [-b,-c,D[i,j]]])
for i,j,k,l in combinations(V,4):
    F.append([-red(i,j),-red(j,k),-red(k,l),-red(i,l)])

# The incoming and outgoing red neighbours of v each form a blue
# clique: in any red triangle the directions must be clockwise.
satvertex = []
for v in V:
    buckets = [[],[]]
    for w in V:
        if w==v:
            continue
        x,d = red(v,w),direction(v,w)
        for t,sgn in enumerate([d,-d]):
            y = pool.id(('oriented-red',v,w,t))
            buckets[t].append(y)
            F.extend([[-y,x],[-y,sgn],[-x,-sgn,y]])
    for bucket in buckets:
        atmost(bucket,6)
    flag = pool.id(('degree12',v))
    satvertex.append(flag)
    for bucket in buckets:
        enc = CardEnc.atleast(lits=bucket,bound=6,vpool=pool,
                              encoding=EncType.seqcounter)
        F.extend([[-flag]+c for c in enc.clauses])
atmost([-f for f in satvertex],12)

# Direct AP7 avoidance, using alternating prefix reachability.
P = {(t,i,j):pool.id(('prefix',t,i,j)) for t in range(2,7) for i,j in E}
for i,j in E:
    x = red(i,j)
    F.append([-P[6,i,j],x])
    if i+1<j:
        for t in range(1,6):
            h,k = (i+1,j) if t%2 else (i,j-1)
            F.append([x,P[t+1,h,k]]+([-P[t,i,j]] if t>1 else []))
        for t in range(2,7):
            h,k = (i+1,j) if t%2==0 else (i,j-1)
            F.append([-P[t,i,j],P[t,h,k]])

# Five greedy deletion rounds: earliest predecessor per column,
# then latest successor per row, alternating. An edge surviving
# all five would extend, in reverse deletion order, to a blue AP7.
# A nonempty bucket deletes exactly one edge.
remaining = {e:-X[e] for e in E}
slots = []
for t in range(5):
    nxt = {}
    groups = {}
    for i,j in remaining:
        groups.setdefault(j if not t%2 else i,[]).append((i,j))
    for group in groups.values():
        group.sort(reverse=bool(t%2))
        prev = None
        for e in group:
            y = remaining[e]
            if prev is None:
                prev = y
                continue
            if t==4:
                F.append([-prev,-y])
            else:
                z = pool.id(('survive',t,e))
                F.extend([[-z,prev],[-z,y],[-prev,-y,z]])
                nxt[e]=z
            u = pool.id(('occupied',t,e))
            F.extend([[-prev,u],[-y,u],[-u,prev,y]])
            prev=u
        slots.append(prev)
    remaining=nxt
assert len(slots)==90
atmost([-b for b in slots],6)

q = {e:(0x2e471ebd2ff7f7f0bf8>>i)&1
     for i,e in enumerate(combinations(range(1,14),2))}
rank = [0]+[v for v in range(1,14) for _ in range(1+(v in {2,3,5,6,7,8,11,12}))]
seed = {e for e in E if q.get((rank[e[0]],rank[e[1]]),0)}
path = (7,15,8,12,9,11,10)
B = [red(i,j) for i,j in pairwise(path)]
def audit(R,vertices):
    c = sum((a,b) in R and (b,c) in R and (c,d) in R and (a,d) in R
            for a,b,c,d in combinations(vertices,4))
    p = sum(not any(e in R for e in ((a,g),(b,g),(b,f),(c,f),(c,h),(d,h)))
            for a,b,c,d,h,f,g in combinations(vertices,7))
    return c,p
assert audit(seed,V)==(0,1)
assert audit(seed,[i for i in V if i!=7])==(0,0)

def checked_rup(formula,proof):
    with Minisat22(bootstrap_with=formula) as s:
        n=0
        for line in proof:
            if line.startswith('d'):
                continue
            words=list(map(int,line.split()))
            assert words[-1]==0
            c=words[:-1]
            ok,_=s.propagate(assumptions=[-u for u in c])
            if ok:
                # Minisat's propagate may not expose an already inconsistent root.
                assert not s.solve(assumptions=[-u for u in c]) and not s.get_core(), \
                    ("not RUP",n,c)
                return n+1
            s.add_clause(c)
            n+=1
            if not c:
                return n
    raise AssertionError("proof without contradiction")

print("unrestricted CNF",pool.top,len(F),"variables, clauses",flush=True)
for b,x in enumerate(B):
    formula=F+[[x]]+[[-z] for z in B[:b]]
    with Glucose4(bootstrap_with=formula,with_proof=True) as s:
        s.set_phases([X[e] if e in seed else -X[e] for e in E])
        timer=Timer(28,s.interrupt)
        timer.start()
        start=monotonic()
        try:
            ans=s.solve_limited(expect_interrupt=True)
        finally:
            timer.cancel()
            timer.join()
            s.clear_interrupt()
        print("branch",b+1,"answer",ans,"seconds",round(monotonic()-start,2),
              "conflicts",s.accum_stats()['conflicts'],flush=True)
        if ans is True:
            m=set(s.get_model())
            R={e for e in E if X[e] in m}
            counts=audit(R,V)
            assert counts==(0,0)
            print("FLIPS",sorted(R^seed),"counts",counts,"tuples",(5985,116280),flush=True)
            break
        if ans is False:
            print("proof additions checked",checked_rup(formula,s.get_proof()),flush=True)
```
