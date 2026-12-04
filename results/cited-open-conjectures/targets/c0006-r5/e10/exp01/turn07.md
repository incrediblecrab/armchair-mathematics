```python
from itertools import combinations
from threading import Timer
from time import monotonic
from pysat.solvers import Solver

# Choose Q from the minimum covers to minimize the number of L's.
# For nonempty X of L-rows, |N(X) outside R-columns| >= |X|+1:
# equality would let us replace the rows X by those columns, obtaining
# an equally small cover with fewer rows. Thus even after deleting q5
# as a target there is a matching saturating L into L or Q. Combine
# it with the original matching into R. In particular q5 starts a path.
# Also every L-vertex can reach at least two Q's: matching into L or
# Q with any specified Q deleted supplies a path to another Q.

start = monotonic()
n = 28
V = range(n)
s = Solver(name="g4")
add = s.add_clause
top = 0
def var():
    global top
    top += 1
    return top
def amo(xs):
    if len(xs) <= 5:
        for x,y in combinations(xs,2):
            add([-x,-y])
    else:
        prev = None
        for x in xs[:-1]:
            z = var()
            add([-x,z])
            if prev is not None:
                add([-prev,z])
                add([-x,-prev])
            prev = z
        add([-xs[-1],-prev])
def one(xs):
    add(xs)
    amo(xs)
def both(x,y):
    v=var()
    add([-v,x]); add([-v,y]); add([v,-x,-y])
    return v

E = {ij:var() for ij in combinations(V,2)}
P,T,C,F,U,W = ({ij:var() for ij in E} for _ in range(6))
for a,b,c in combinations(V,3):
    x,y,z = E[a,b],E[b,c],E[a,c]
    add([-x,-y,P[a,c]])
    add([-P[a,b],-y,T[a,c]])
    add([-P[a,b],-T[b,c],-z])
    add([z,y,C[b,c]])
    add([x,z,F[a,c]])
    add([-C[a,c],U[a,b]])
    add([-F[b,c],W[a,c]])
for ij,z in E.items():
    add([-U[ij],z,-W[ij]])

# Ordered selection of five Q vertices by an exact prefix-count automaton.
G = [[var() for t in range(6)] for i in range(n+1)]
Q = [[var() for t in range(5)] for i in V]
L = [var() for i in V]
R = [var() for i in V]
for row in G: one(row)
add([G[0][0]]); add([G[n][5]])
for i in V:
    one([L[i],R[i]]+Q[i])
    for t in range(6):
        role = L[i] if t<3 else R[i]
        add([-G[i][t],role]+([Q[i][t]] if t<5 else []))
        add([-G[i][t],-role,G[i+1][t]])
        if t<5:
            add([-Q[i][t],G[i][t]])
            add([-Q[i][t],G[i+1][t+1]])

match = {ij:var() for ij in E}
for (i,j),e in E.items():
    w=match[i,j]
    add([-e,L[i],R[j]])
    add([-w,e]); add([-w,-L[i],-R[j]])
    add([-w,-Q[j][4]])
for i in V:
    out=[match[i,j] for j in range(i+1,n)]
    inc=[match[j,i] for j in range(i)]
    amo(out); amo(inc)
    add([-L[i]]+out); add([-R[i]]+inc)

# Direct colour of x to each distinguished Q, without assuming
# its physical position. The Q+x copy gives these six short clauses.
adj = [[var() for t in range(5)] for i in V]
for i in V:
    for t in range(5):
        add([-Q[i][t],-adj[i][t]])
        for j in V:
            if i==j: continue
            e=E[min(i,j),max(i,j)]
            add([-Q[j][t],-adj[i][t],e])
            add([-Q[j][t],adj[i][t],-e])
    for t,arms in enumerate(((4,),(3,4),(2,3),(2,),(1,2),(0,1))):
        add([-G[i][t],-(L[i] if t<3 else R[i])]+[adj[i][k] for k in arms])

# An L-vertex reaches a Q either directly or via another L-vertex.
reach = [[var() for k in range(5)] for i in V]
for i in reversed(V):
    for k in range(5):
        v=reach[i][k]
        add([-v,L[i]])
        choices=[adj[i][k]]
        for j in range(i+1,n):
            u=both(E[i,j],reach[j][k])
            choices.append(u)
        add([-v]+choices)
    for k in range(5):
        add([-L[i]]+[v for t,v in enumerate(reach[i]) if t!=k])

# Longest red paths in both directions. Turn 1 excludes 11 vertices;
# turn 2 excludes disjoint (10,6), (9,7), (8,8).
H = {(i,t):var() for i in V for t in range(2,11)}
J = {(i,t):var() for i in V for t in range(2,11)}
for i in V:
    for t in range(2,11):
        if t>i+1: add([-H[i,t]])
        if t>n-i: add([-J[i,t]])
        if t>2:
            add([-H[i,t],H[i,t-1]])
            add([-J[i,t],J[i,t-1]])
        add([-H[i,t],-J[i,12-t]])
for (i,j),e in E.items():
    add([-e,H[j,2]]); add([-e,J[i,2]])
    add([-e,-H[i,10]]); add([-e,-J[j,10]])
    for t in range(2,10):
        add([-e,-H[i,t],H[j,t+1]])
        add([-e,-J[j,t],J[i,t+1]])
    for a in range(6,11):
        add([-H[i,a],-J[j,16-a]])

def timed(ass,sec):
    sec=min(sec, max(.05, 266+start-monotonic()))
    timer=Timer(sec,s.interrupt)
    timer.daemon=True; timer.start()
    try:
        return s.solve_limited(assumptions=ass,expect_interrupt=True)
    finally:
        timer.cancel(); timer.join(); s.clear_interrupt()

def check():
    m=set(s.get_model())
    red={ij for ij,e in E.items() if e in m}
    nr=nb=nt=0
    for a,b,c,d,e,f in combinations(V,6):
        nt+=1
        nr+=all(x in red for x in ((a,b),(b,c),(c,d),(d,e),(e,f),(a,f)))
        nb+=all(x not in red for x in ((a,f),(b,f),(b,e),(c,e),(c,d)))
    assert nt==376740 and nr==nb==0
    print("COUNTEREXAMPLE",nt,nr,nb,"one-based red edges",
          [(i+1,j+1) for i,j in sorted(red)],flush=True)
    raise SystemExit

# Break only on Q's median, not on all five coordinates. Learn projected
# cores from fixed (median,last) placements if an entire median times out.
medians = sorted(range(2,26),key=lambda m:min(m-2,25-m))
open_m=[]
closed=[]
for m in medians:
    ans=timed([Q[m][2]],3)
    if ans is True: check()
    if ans is False:
        closed.append(m); add([-Q[m][2]])
    else: open_m.append(m)
print("canonical median (one-based) excluded",[m+1 for m in closed],
      "unresolved",[m+1 for m in open_m],"seconds",round(monotonic()-start,2),flush=True)

todo=sorted(((m,f) for m in open_m for f in range(m+2,n)),
            key=lambda mf:(min(mf[1]-mf[0]-2,27-mf[1]),mf[0]))
cores=[]
unknown=[]
for m,f in todo:
    if monotonic()-start>263: break
    ass=[Q[m][2],Q[f][4]]
    if any(c.issubset(ass) for c in cores): continue
    ans=timed(ass,.8)
    if ans is True: check()
    if ans is False:
        core=frozenset(s.get_core() or [])
        cores.append(core)
        add([-x for x in core])
    else: unknown.append((m,f))
def excluded(m,f):
    return m in closed or any(c.issubset((Q[m][2],Q[f][4])) for c in cores)
pairs=[(m,f) for m in medians for f in range(m+2,n) if excluded(m,f)]
print("excluded (q3,q5) pairs:",len(pairs),"of",sum(n-m-2 for m in medians),
      "one-based ranges for q5 by q3:",flush=True)
for m in medians:
    fs=[f+1 for mm,f in pairs if m==mm]
    if fs: print(m+1,fs,flush=True)
print("canonical placements not excluded:",
      sum(not excluded(t[2],t[4]) for t in combinations(V,5)),flush=True)
s.delete()
```
