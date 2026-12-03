```python
from itertools import combinations
from functools import cache
from threading import Timer
from time import monotonic
from math import comb
from pysat.card import ITotalizer
from pysat.solvers import Solver

start = monotonic()
V = range(1,29)
M = range(3,28)
T = range(2,29)
E = {ab:i+1 for i,ab in enumerate(combinations(M,2))}
C = []
nv = len(E)

def new():
    global nv
    nv += 1
    return nv

def no(x):
    return not x if type(x) is bool else -x

def add(*xs):
    if not any(x is True for x in xs):
        C.append([x for x in xs if x is not False])

def both(x,y):
    if x is False or y is False: return False
    if x is True: return y
    if y is True: return x
    z = new()
    add(-z,x); add(-z,y); add(z,no(x),no(y))
    return z

def gate(old,x,y):
    if old is True or x is False or y is False: return old
    if old is False: return both(x,y)
    z = new()
    add(no(old),z); add(no(x),no(y),z)
    add(-z,old,x); add(-z,old,y)
    return z

def step(t,x):
    return [True]+[gate(t[k],x,t[k-1]) for k in range(1,len(t))]

def thresh(xs,cap):
    t = [True]+[False]*cap
    for x in xs: t = step(t,x)
    return t

def total(xs,cap):
    global nv
    ls = [x for x in xs if type(x) is int]
    fixed = sum(x is True for x in xs)
    it = ITotalizer(lits=ls,ubound=cap,top_id=nv)
    nv = it.top_id
    C.extend(it.cnf.clauses)
    out = list(it.rhs)
    it.delete()
    return lambda b: False if b<fixed else -out[b-fixed]

@cache
def path(m,a,b):
    if b-a+1<m: return False
    if m==1: return True
    if m%2: old,inner = path(m,a,b-1),path(m-1,a+1,b)
    else: old,inner = path(m,a+1,b),path(m-1,a,b-1)
    z = gate(old,-E[a,b],inner)
    if m>=3: add(no(z),path(m-2,a,b))
    return z

K = {j:path(6,3,j) for j in M}
G = {j:path(8,3,j) for j in M}
L = {j:path(7,j,27) for j in M}
for a,b in E: add(E[a,b],no(path(8,a+1,b)))
for a,b,c,d in combinations(M,4):
    add(-E[a,b],-E[b,c],-E[c,d],-E[a,d])
for X in (K,L):
    side = {a:new() for a in M}
    for a,b in E:
        add(-E[a,b],no(X[b]),side[a])
        add(-E[a,b],no(X[a]),-side[b])
    for a,b,c in combinations(M,3):
        add(no(X[a]),-E[a,b],-E[b,c],no(X[c]))
add(*(both(path(5,j,27),no(L[j])) for j in M))

# Minimal p=28 frame: do NOT make the two left rows twins.
# The red neighbours of 1,2,28 in M need only be G,K,L respectively.
# The three exceptional vertices are pairwise blue. Every original
# solution projects to this frame without changing any middle edge.
r = dict(E)
for j in M:
    r[1,j],r[2,j],r[j,28] = G[j],K[j],L[j]
r[1,2] = r[1,28] = r[2,28] = False

arc = {}
for (a,b),x in r.items():
    if a==1: continue
    if x is False:
        arc[a,b] = arc[b,a] = False
        continue
    f,v = arc[a,b],arc[b,a] = new(),new()
    add(-f,x); add(-v,x); add(-f,-v); add(no(x),f,v)
for a,b,c in combinations(T,3):
    nt = (no(r[a,b]),no(r[b,c]),no(r[a,c]))
    for x,y,z in ((a,b,c),(b,c,a),(c,a,b)):
        add(*nt,arc[x,y])
        yz = r[min(y,z),max(y,z)]
        add(no(arc[x,y]),no(arc[x,z]),no(yz))
        add(no(arc[y,x]),no(arc[z,x]),no(yz))

miss,overlap = [],[]
for v in T:
    for s in (0,1):
        get = lambda j: arc[(v,j) if s==0 else (j,v)]
        left = False if v not in M else get(2)
        right = False if v not in M else get(28)
        if v in M: overlap.append(both(left,right))
        t = [True]+[False]*8
        pre = {}
        for j in M:
            x = False if j==v else get(j)
            pre[j] = t
            add(no(t[8]),no(x))
            add(no(t[5]),no(x),no(left))
            add(no(t[6]),no(x),no(right))
            add(no(t[5]),no(x),K[j])
            add(no(t[7]),no(x),G[j])
            for a in range(3,j-4):
                if a==v: continue
                add(no(get(a)),pre[a][1],no(t[5]),E[a,j],K[j])
                add(no(get(a)),pre[a][1],no(t[7]),E[a,j],G[j])
                if a<j-6: add(no(t[7]),no(x),E[a,j],pre[a+1][1])
            t = step(t,x)
        if v in M:
            for k in range(1,9):
                x = no(t[k])
                if k>=6: x = both(x,no(left))
                if k>=7: x = both(x,no(right))
                miss.append(x)
        t = [True]+[False]*6
        for j in reversed(M):
            x = False if j==v else get(j)
            add(no(x),no(t[6]),L[j])
            t = step(t,x)
    if v in M:
        # At the linear-order cut every selected neighbour is blue
        # to each exceptional red neighbour of v, irrespective of
        # whether that exceptional neighbour is incoming or outgoing.
        seq = [arc[j,v] for j in M if j>v]+[arc[v,j] for j in M if j<v]
        t = thresh(seq,9)
        add(no(t[9])); add(no(K[v]),no(t[6])); add(no(L[v]),no(t[7]))

B = thresh(overlap,6)
add(B[5]); add(-B[6])
kt = thresh(K.values(),17)
qt = thresh([both(K[j],no(G[j])) for j in M],4)
add(kt[12]); add(-kt[17]); add(qt[1]); add(-qt[4])
seen = False
for j in M:
    add(no(G[j]),seen)
    add(qt[2],no(seen),no(K[j]),G[j])
    seen = gate(seen,K[j],True)

# Middle inward deficit m: first four rounds have 90 possible anchors.
pm = []
for k in (2,3,4,5):
    aa = ([path(k,j,27) for j in range(3,29-k)] if k%2 else
          [path(k,3,j) for j in range(k+2,28)])
    pm.extend(no(x) for x in aa)
assert len(pm)==90
# Middle blue count = 90-m+|K|+|L|+|G|. In the MINIMAL frame the
# full blue count is therefore precisely 168-m, not 168-m-|K\G|.
# Peeling in the opposite direction yields a second count of m.
layer = {ab:no(x) for ab,x in r.items()}
om = []
for rnd in range(1,8):
    lo,hi = 1+rnd//2,28-(rnd-1)//2
    groups = ([[(i,j) for i in range(lo,j)] for j in range(lo+1,hi+1)]
              if rnd%2 else
              [[(i,j) for j in range(hi,i,-1)] for i in range(lo,hi)])
    nxt = {}
    for group in groups:
        seen = False
        for ab in group:
            x = layer.get(ab,False)
            nxt[ab] = both(x,seen)
            seen = gate(seen,x,True)
        om.append(no(seen))
    layer = nxt
for x in layer.values(): add(no(x))
assert len(om)==168
MM,OM,FF = total(pm,2),total(om,2),total(miss,4)

def verify(model):
    pos = set(model)
    A = [[False]*29 for _ in range(29)]
    for (a,b),x in r.items():
        A[a][b] = A[b][a] = x is not False and x in pos
    print("HEX"," ".join(format(sum(int(A[a][b])<<(b-a-1)
          for b in range(a+1,29)),"x") for a in V),flush=True)
    red = sum(A[a][b] and A[b][c] and A[c][d] and A[a][d]
              for a,b,c,d in combinations(V,4))
    ap = [0]*3
    for a,b,c,d,e,f,g,h,i in combinations(V,9):
        if not (A[a][i] or A[b][i] or A[b][h] or A[c][h] or
                A[c][g] or A[d][g] or A[d][f] or A[e][f]):
            ap[int(a<=2)+int(b<=2)] += 1
    H = {}
    for k in (6,8):
        H[k] = set()
        for u in combinations(range(3,29),k):
            w = [u[-1-i//2] if i%2==0 else u[i//2] for i in range(k)]
            if all(not A[x][y] for x,y in zip(w,w[1:])): H[k].add(u[-1])
    p = min((j for j in H[6] if not A[2][j]),default=None)
    print("MC4",red,"/",comb(28,4),"AP9",ap,"/",comb(28,9),
          "H6/H8",sorted(H[6]),sorted(H[8]),"least p",p,flush=True)
    assert red==sum(ap)==0 and p==28

# At b=5, the exact capacity identity is F+2m=k-10-2q,
# k=|K|, q=|K\G|. These cells exhaust the whole stratum.
jobs = [(k,q,m,k-10-2*q-2*m) for k in range(12,17)
        for q in range(1,4) for m in range(3) if k-10-2*q>=2*m]
jobs.sort(key=lambda t:(t[3],-t[2],-t[0]))
print("p=28, b=5, exact (k,q,m,F) cells",jobs,
      "vars/clauses",nv,len(C),flush=True)
dead = set()
with Solver(name="mcb",bootstrap_with=C) as s:
    sat = False
    for sec in (.8,3,10,26,60):
        for job in jobs:
            left = 250-(monotonic()-start)
            if job in dead or left<=0: continue
            k,q,m,f = job
            ass = [kt[k],-kt[k+1],qt[q],-qt[q+1],MM(m),OM(m),FF(f)]
            if any(x is False for x in ass):
                dead.add(job)
                continue
            tm = Timer(min(left,sec),s.interrupt)
            tm.start()
            try:
                ans = s.solve_limited(assumptions=[x for x in ass if x is not True],
                                      expect_interrupt=True)
            finally:
                tm.cancel(); tm.join(); s.clear_interrupt()
            if ans is True:
                print("SAT",job,flush=True)
                verify(s.get_model()); sat=True; break
            if ans is False:
                core = s.get_core()
                if core is not None: s.add_clause([-x for x in core])
                dead.add(job)
                print("UNSAT",job,flush=True)
        print("pass",sec,"refuted",len(dead),"of",len(jobs),
              "conflicts",s.accum_stats()["conflicts"],flush=True)
        if sat or len(dead)==len(jobs) or monotonic()-start>=250: break
    print("p=28 b=5 remaining",sorted(set(jobs)-dead),"elapsed",
          round(monotonic()-start,1),flush=True)
```
