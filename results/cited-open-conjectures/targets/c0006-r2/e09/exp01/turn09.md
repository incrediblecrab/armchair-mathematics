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
T = range(2,29)
E = {ab:i+1 for i,ab in enumerate(combinations(S,2))}
C = []
nv = len(E)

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

def step(t,x):
    return [True]+[gate(t[k],x,t[k-1]) for k in range(1,len(t))]

def thresholds(xs,cap):
    t = [True]+[False]*cap
    for x in xs: t = step(t,x)
    return t

h = {j:path(6,3,j) for j in S}
g = {j:path(8,3,j) for j in S}
for a,b in E: add(E[a,b],neg(path(8,a+1,b)))
for a,b,c,d in combinations(S,4):
    add(-E[a,b],-E[b,c],-E[c,d],-E[a,d])
for a,b,c in combinations(S,3):
    add(neg(h[a]),-E[a,b],-E[b,c],neg(h[c]))

# p=none: red twin rows equal to H6, so the red neighbourhood of
# every vertex meets H6 on only one side of that vertex.
side = {a:new() for a in S}
for a,b in E:
    add(-E[a,b],neg(h[b]),side[a])
    add(-E[a,b],neg(h[a]),-side[b])

r = dict(E)
r.update({(2,j):h[j] for j in S})
arc = {}
for (a,b),x in r.items():
    if x is False:
        arc[a,b] = arc[b,a] = False
        continue
    f,v = arc[a,b],arc[b,a] = new(),new()
    add(-f,x); add(-v,x); add(-f,-v); add(neg(x),f,v)
for a,b,c in combinations(T,3):
    no_triangle = (neg(r[a,b]),neg(r[b,c]),neg(r[a,c]))
    for x,y,z in ((a,b,c),(b,c,a),(c,a,b)):
        add(*no_triangle,arc[x,y])
        yz = r[min(y,z),max(y,z)]
        add(neg(arc[x,y]),neg(arc[x,z]),neg(yz))
        add(neg(arc[y,x]),neg(arc[z,x]),neg(yz))

H,G = thresholds(h.values(),17),thresholds(g.values(),17)
class_miss = []
for v in T:
    for side_idx in (0,1):
        get = lambda j: arc[(v,j) if side_idx==0 else (j,v)]
        twin = False if v==2 else get(2)
        t = [True]+[False]*8
        earlier = {}
        for j in S:
            x = False if j==v else get(j)
            earlier[j] = t
            add(neg(t[8]),neg(x))
            add(neg(t[5]),neg(x),neg(twin))
            add(neg(t[5]),neg(x),h[j])
            add(neg(t[7]),neg(x),g[j])
            for a in range(3,j-4):
                if a==v: continue
                xa = get(a)
                # If a is among the first k class members and k+4
                # members precede j, a can start a left AP5 ending
                # below j. A blue aj then witnesses j in H6.
                for k in (1,2):
                    add(neg(xa),earlier[a][k],neg(t[k+4]),E[a,j],h[j])
                    add(neg(xa),earlier[a][k],neg(t[k+6]),E[a,j],g[j])
                # If j is the 8th member, nobody earlier than the
                # clique minimum can have a blue edge to j.
            if t[7] is not False:
                for a in range(3,j-6):
                    nonempty = earlier[a+1][1]
                    add(neg(t[7]),neg(x),E[a,j],nonempty)
            t = step(t,x)
        if v==2: continue
        for k in range(1,9):
            if k<=5:
                class_miss.append(neg(t[k]))
            else:
                q = new()
                add(twin,t[k],q); add(-q,neg(twin)); add(-q,neg(t[k]))
                class_miss.append(q)

# Exact joint deficit. At alternate rounds delete the greatest lower
# endpoint per surviving column and the least upper endpoint per
# surviving row. Induction: the surviving edges after s rounds are
# the extreme edges of alternating (s+2)-paths, right-start if s is
# even. Hence the number of deleted edges is exactly the number of
# anchors at that round, not merely bounded by it.
peel_miss = []
for m in (2,3,4,5,7):
    anchors = ([path(m,a,28) for a in range(3,30-m)] if m%2
               else [path(m,3,b) for b in range(m+2,29)])
    assert len(anchors)==27-m and all(type(x) is int for x in anchors)
    peel_miss.extend(-x for x in anchors)
assert len(peel_miss)==114

def total(xs,bound):
    global nv
    assert all(type(x) is int for x in xs)
    obj = ITotalizer(lits=xs,ubound=bound,top_id=nv)
    nv = obj.top_id
    C.extend(obj.cnf.clauses)
    out = list(obj.rhs)
    obj.delete()
    return out

M = total(peel_miss,3)
F = total(class_miss,5)
# For an avoiding suffix, |blue|=114+d+t-M; the total red
# class capacity is 416-3d. Thus F + 2M = 2t-d-6 exactly.
cells = [(11,10),(12,11),(13,11),(13,12),(14,12)]
jobs = [(d,t,m) for d,t in cells for m in range(1+(2*t-d-6)//2)]
jobs.sort(key=lambda z:(2*z[1]-z[0]-6-2*z[2],-z[2],z[0]))
print("p=none unresolved cells",cells,"exact (d,t,M) subcases",jobs,
      "vars/clauses",nv,len(C),flush=True)

def verify(model):
    pos = set(model)
    A = [[False]*29 for _ in range(29)]
    for (a,b),x in E.items(): A[a][b] = A[b][a] = x in pos
    for u in (1,2):
        for j in S: A[u][j] = A[j][u] = h[j] is not False and h[j] in pos
    print("HEX"," ".join(format(sum(int(A[a][b])<<(b-a-1)
          for b in range(a+1,29)),"x") for a in range(1,29)),flush=True)
    red = sum(A[a][b] and A[b][c] and A[c][d] and A[a][d]
              for a,b,c,d in combinations(range(1,29),4))
    ap = [0]*3
    for a,b,c,d,e,f,g0,h0,i in combinations(range(1,29),9):
        if not (A[a][i] or A[b][i] or A[b][h0] or A[c][h0] or
                A[c][g0] or A[d][g0] or A[d][f] or A[e][f]):
            ap[int(a<=2)+int(b<=2)] += 1
    for m,vs in ((6,h),(8,g)):
        Hm = set()
        for u in combinations(S,m):
            w = [u[-1-k//2] if k%2==0 else u[k//2] for k in range(m)]
            if all(not A[x][y] for x,y in zip(w,w[1:])): Hm.add(u[-1])
        assert Hm=={j for j in S if vs[j] is not False and vs[j] in pos}
        print("H",m,sorted(Hm),flush=True)
    print("MC4",red,"/",comb(28,4),"AP9",ap,"/",comb(28,9),flush=True)
    assert red==sum(ap)==0

dead = set()
with Solver(name="mcb",bootstrap_with=C) as s:
    sat = False
    for sec in (1.5,6,18,40):
        for d,t,m in jobs:
            left = 250-(monotonic()-start)
            if (d,t,m) in dead or left<=0: continue
            deficit = 2*t-d-6-2*m
            ass = [H[d],-H[d+1],G[t],-G[t+1],-M[m],-F[deficit]]
            tm = Timer(min(left,sec),s.interrupt)
            tm.start()
            try:
                ans = s.solve_limited(assumptions=ass,expect_interrupt=True)
            finally:
                tm.cancel(); tm.join(); s.clear_interrupt()
            if ans is True:
                print("SAT",d,t,m,flush=True)
                verify(s.get_model()); sat=True; break
            if ans is False:
                dead.add((d,t,m))
                core = s.get_core()
                if core is not None: s.add_clause([-x for x in core])
                print("UNSAT d,t,M,F",d,t,m,deficit,flush=True)
        print("pass",sec,"refuted",len(dead),"of",len(jobs),
              "conflicts",s.accum_stats()["conflicts"],flush=True)
        if sat or len(dead)==len(jobs) or monotonic()-start>=250: break
    print("none-branch unresolved subcases",sorted(set(jobs)-dead),
          "elapsed",round(monotonic()-start,2),flush=True)
```
