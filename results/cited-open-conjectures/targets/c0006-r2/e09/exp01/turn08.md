```python
from itertools import combinations
from functools import cache
from threading import Timer
from time import monotonic
from math import comb
from pysat.solvers import Solver
from pysat.card import ITotalizer

start = monotonic()
S = range(3,29)
pairs = list(combinations(S,2))
E = {ab:i+1 for i,ab in enumerate(pairs)}
nv = len(E)
C = []

def new():
    global nv
    nv += 1
    return nv

def neg(x):
    return not x if type(x) is bool else -x

def add(*xs):
    if not any(x is True for x in xs):
        C.append([x for x in xs if x is not False])

def gate(old,x,y):
    if old is True or x is False or y is False: return old
    if old is False and y is True: return x
    z = new()
    add(neg(old),z); add(neg(x),neg(y),z)
    add(-z,old,x); add(-z,old,y)
    return z

@cache
def path(m,a,b):
    if b-a+1<m: return False
    if m==1: return True
    if m%2: old,inner = path(m,a,b-1),path(m-1,a+1,b)
    else: old,inner = path(m,a+1,b),path(m-1,a,b-1)
    z = gate(old,-E[a,b],inner)
    if m>=3: add(neg(z),path(m-2,a,b))
    return z

h = {j:path(6,3,j) for j in S}
g = {j:path(8,3,j) for j in S}
for a,b in pairs:
    add(E[a,b],neg(path(8,a+1,b)))
for a,b,c,d in combinations(S,4):
    add(-E[a,b],-E[b,c],-E[c,d],-E[a,d])
for a,b,c in combinations(S,3):
    add(neg(h[a]),-E[a,b],-E[b,c],neg(h[c]))

# Canonical none branch: make 1 and 2 twins, red exactly to H6.
# Use one virtual twin, numbered 2, in the red-triangle orientation.
# Any edge in two triangles has both third vertices on the same
# cyclic side, since opposite sides give a forbidden ordered MC4.
T = range(2,29)
r = dict(E)
r.update({(2,a):h[a] for a in S})
arc = {}
for (a,b),x in r.items():
    if x is False:
        arc[a,b] = arc[b,a] = False
        continue
    f,v = arc[a,b],arc[b,a] = new(),new()
    add(-f,x); add(-v,x); add(-f,-v); add(neg(x),f,v)
for a,b,c in combinations(T,3):
    rs = [neg(r[a,b]),neg(r[b,c]),neg(r[a,c])]
    for x,y,z in ((a,b,c),(b,c,a),(c,a,b)):
        add(*rs,arc[x,y])
        add(neg(arc[x,y]),neg(arc[x,z]),neg(r[min(y,z),max(y,z)]))
        add(neg(arc[y,x]),neg(arc[z,x]),neg(r[min(y,z),max(y,z)]))

def step(prev,x):
    return [True]+[gate(prev[k],x,prev[k-1]) for k in range(1,len(prev))]

def thresh(xs,cap):
    t = [True]+[False]*cap
    for x in xs: t = step(t,x)
    return t

H,G = thresh(h.values(),17),thresh(g.values(),17)
add(H[9]); add(neg(H[17]))
miss = []
for v in S:
    for side in (0,1):
        get = lambda j: arc[(v,j) if side==0 else (j,v)]
        twin = get(2)
        t = [True]+[False]*8
        nonempty = {}
        for j in S:
            if j==v:
                nonempty[j] = t[1]
                continue
            x = get(j)
            add(neg(t[8]),neg(x))
            add(neg(t[5]),neg(x),neg(twin))
            add(neg(t[5]),neg(x),h[j])
            add(neg(t[7]),neg(x),g[j])
            # For an 8-clique ending at j, the clique minimum must be
            # the first blue suffix neighbour of j, or one can prepend.
            if t[7] is not False:
                for a in range(3,j-6):
                    add(neg(t[7]),neg(x),E[a,j],nonempty[a])
            t = step(t,x)
            nonempty[j] = t[1]
        # Suffix class capacity is 5 if it contains the twin (all
        # its suffix members are outside H6); otherwise it is 8.
        for k in range(1,9):
            if k<=5:
                miss.append(neg(t[k]))
            else:
                q = new()
                add(twin,t[k],q); add(-q,neg(twin)); add(-q,neg(t[k]))
                miss.append(q)

# Inward peeling of suffix blues: remove greatest lower endpoint
# per column, then least upper endpoint per row, alternating. Round
# capacities are 25,24,23,22,d,20,t. After 7 rounds no edge survives.
# Sum of suffix red-class capacities is 416-3d; twice its red-edge
# count is at least 2(325-114-d-t). Hence total unused capacity
# is at most 2t-d-6. This is often only zero, one or two.
tot = ITotalizer(lits=miss,ubound=10,top_id=nv)
nv = tot.top_id
C.extend(tot.cnf.clauses)
slack = list(tot.rhs)
tot.delete()
for d in range(9,17):
    add(neg(H[d]),G[(d+7)//2])

def verify(model):
    pos = set(model)
    A = [[False]*29 for _ in range(29)]
    for (a,b),i in E.items(): A[a][b] = A[b][a] = i in pos
    for u in (1,2):
        for j in S: A[u][j] = A[j][u] = h[j] is not False and h[j] in pos
    print("HEX"," ".join(format(sum(int(A[a][b])<<(b-a-1)
          for b in range(a+1,29)),"x") for a in range(1,29)),flush=True)
    red = sum(A[a][b] and A[b][c] and A[c][d] and A[a][d]
              for a,b,c,d in combinations(range(1,29),4))
    ap = [0]*3
    for a,b,c,d,e,f,g0,h0,i in combinations(range(1,29),9):
        if not (A[a][i] or A[i][b] or A[b][h0] or A[h0][c] or
                A[c][g0] or A[g0][d] or A[d][f] or A[f][e]):
            ap[int(a<=2)+int(b<=2)] += 1
    for m,vs in ((6,h),(8,g)):
        Hm = set()
        for t in combinations(S,m):
            w = [t[-1-i//2] if i%2==0 else t[i//2] for i in range(m)]
            if all(not A[x][y] for x,y in zip(w,w[1:])): Hm.add(t[-1])
        assert Hm=={j for j in S if vs[j] is not False and vs[j] in pos}
        print("H",m,sorted(Hm),flush=True)
    print("MC4",red,"/",comb(28,4),"AP9",ap,"/",comb(28,9),flush=True)
    assert red==sum(ap)==0

def timed(s,ass,t):
    tm = Timer(max(.01,t),s.interrupt)
    tm.start()
    try: return s.solve_limited(assumptions=ass,expect_interrupt=True)
    finally:
        tm.cancel(); tm.join(); s.clear_interrupt()

cells = sorted(((d,t) for d in range(9,17) for t in range((d+7)//2,d+1)),
               key=lambda z:(2*z[1]-z[0]-6,z[0]))
prior = {(9,9),(10,10),(11,11),(12,12),(13,13),(14,13),(14,14)}
prior.update((d,t) for d,t in cells if d>=15)
# No previous UNSAT result is assumed by this run.
cells.sort(key=lambda z:z in prior)
print("none branch variables/clauses",nv,len(C),"first probe cells",
      [(d,t,2*t-d-6) for d,t in cells if (d,t) not in prior],flush=True)
dead = set()
with Solver(name="mcb",bootstrap_with=C) as s:
    found = False
    for sec in (.75,3,12,35):
        for d,t in cells:
            if (d,t) in dead or monotonic()-start>=248: continue
            b = 2*t-d-6
            ass = [H[d],-H[d+1],G[t],-G[t+1],-slack[b]]
            ans = timed(s,ass,min(sec,248-(monotonic()-start)))
            if ans is True:
                print("SAT",d,t,flush=True)
                verify(s.get_model()); found=True; break
            if ans is False:
                dead.add((d,t))
                core = s.get_core()
                if core is not None: s.add_clause([-x for x in core])
                print("UNSAT d,t,slack",d,t,b,flush=True)
        print("pass",sec,"refuted",len(dead),"new vs turn 7",sorted(dead-prior),
              "conflicts",s.accum_stats()["conflicts"],flush=True)
        if found or len(dead)==len(cells) or monotonic()-start>=248: break
    print("still open across the two runs",sorted(set(cells)-dead-prior),
          "elapsed",round(monotonic()-start,2),flush=True)
```
