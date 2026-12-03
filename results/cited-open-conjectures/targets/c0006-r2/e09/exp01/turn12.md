```python
from itertools import combinations
from functools import cache
from threading import Timer
from time import monotonic
from math import comb
from pysat.card import ITotalizer
from pysat.solvers import Solver

start = monotonic()
M = range(3,28)
T = range(2,29)
V = range(1,29)
E = {ab:i+1 for i,ab in enumerate(combinations(M,2))}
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

def AND(x,y):
    if x is False or y is False: return False
    if x is True: return y
    if y is True: return x
    z = new()
    add(-z,x); add(-z,y); add(z,neg(x),neg(y))
    return z

def gate(old,x,y):
    if old is True or x is False or y is False: return old
    if old is False: return AND(x,y)
    z = new()
    add(neg(old),z); add(neg(x),neg(y),z)
    add(-z,old,x); add(-z,old,y)
    return z

def step(t,x):
    return [True]+[gate(t[k],x,t[k-1]) for k in range(1,len(t))]

def thresholds(xs,cap):
    t = [True]+[False]*cap
    for x in xs: t = step(t,x)
    return t

def total(xs,cap):
    global nv
    xs = [x for x in xs if x is not False]
    assert all(type(x) is int for x in xs)
    obj = ITotalizer(lits=xs,ubound=cap,top_id=nv)
    nv = obj.top_id
    C.extend(obj.cnf.clauses)
    out = list(obj.rhs)
    obj.delete()
    return out

@cache
def path(m,a,b):
    if b-a+1<m: return False
    if m==1: return True
    if m%2: old,inner = path(m,a,b-1),path(m-1,a+1,b)
    else: old,inner = path(m,a+1,b),path(m-1,a,b-1)
    z = gate(old,-E[a,b],inner)
    if m>=3: add(neg(z),path(m-2,a,b))
    return z

K = {j:path(6,3,j) for j in M}
G = {j:path(8,3,j) for j in M}
L = {j:path(7,j,27) for j in M}
for a,b in E: add(E[a,b],neg(path(8,a+1,b)))
for a,b,c,d in combinations(M,4):
    add(-E[a,b],-E[b,c],-E[c,d],-E[a,d])
for a,b,c in combinations(M,3):
    for X in (K,L): add(neg(X[a]),-E[a,b],-E[b,c],neg(X[c]))

# p=28: retain all 300 middle edges. Vertex 2 must be red to K.
# A start in L must be red to 28, since otherwise 2,28 would prepend
# to its AP7. These two necessary neighbourhoods are D-independent.
# Conversely the canonical rows below suffice, provided 28 is in H6.
add(*(AND(path(5,j,27),neg(L[j])) for j in M))
prior = False
for j in M:
    add(neg(G[j]),prior)
    prior = gate(prior,K[j],True)

r = dict(E)
for j in M:
    r[1,j] = r[2,j] = K[j]
    r[j,28] = L[j]
r[1,2] = r[1,28] = r[2,28] = False

arc = {}
for (a,b),x in r.items():
    if a==1: continue
    if x is False:
        arc[a,b] = arc[b,a] = False
        continue
    f,v = arc[a,b],arc[b,a] = new(),new()
    add(-f,x); add(-v,x); add(-f,-v); add(neg(x),f,v)
for a,b,c in combinations(T,3):
    nt = (neg(r[a,b]),neg(r[b,c]),neg(r[a,c]))
    for x,y,z in ((a,b,c),(b,c,a),(c,a,b)):
        add(*nt,arc[x,y])
        yz = r[min(y,z),max(y,z)]
        add(neg(arc[x,y]),neg(arc[x,z]),neg(yz))
        add(neg(arc[y,x]),neg(arc[z,x]),neg(yz))

miss,overlap = [],[]
for v in T:
    for s in (0,1):
        get = lambda j: arc[(v,j) if s==0 else (j,v)]
        left = False if v not in M else get(2)
        right = False if v not in M else get(28)
        if v in M: overlap.append(AND(left,right))
        t = [True]+[False]*8
        pre = {}
        for j in M:
            x = False if j==v else get(j)
            pre[j] = t
            add(neg(t[8]),neg(x))
            add(neg(t[5]),neg(x),neg(left))
            add(neg(t[6]),neg(x),neg(right))
            add(neg(t[5]),neg(x),K[j])
            add(neg(t[7]),neg(x),G[j])
            for a in range(3,j-4):
                if a==v: continue
                add(neg(get(a)),pre[a][1],neg(t[5]),E[a,j],K[j])
                add(neg(get(a)),pre[a][1],neg(t[7]),E[a,j],G[j])
                if a<j-6: add(neg(t[7]),neg(x),E[a,j],pre[a+1][1])
            t = step(t,x)
        if v in M:
            for k in range(1,9):
                x = neg(t[k])
                if k>=6: x = AND(x,neg(left))
                if k>=7: x = AND(x,neg(right))
                miss.append(x)
        t = [True]+[False]*6
        for j in reversed(M):
            x = False if j==v else get(j)
            add(neg(x),neg(t[6]),L[j])
            t = step(t,x)

    # In cyclic order after v, red edges among red neighbours can
    # only go from an earlier outgoing to a later incoming neighbour.
    # Incoming before a cut plus outgoing after it is a BLUE CLIQUE.
    seq = [j for j in M if j>v]+[j for j in M if j<v]
    gap = sum(j>v for j in M)
    A = [[True]+[False]*9]
    Z = [[True]+[False]*9]
    for j in seq: A.append(step(A[-1],arc[j,v]))
    for j in reversed(seq): Z.append(step(Z[-1],arc[v,j]))
    for cut in range(1,len(seq)):
        caps = [(8,True)]
        if v in M:
            for z,cap in ((2,5),(28,6)):
                eligible = (r[min(v,z),max(v,z)] if cut==gap else
                            arc[v,z] if cut<gap else arc[z,v])
                caps.append((cap,eligible))
        for cap,condition in caps:
            for i in range(cap+2):
                add(neg(condition),neg(A[cut][i]),neg(Z[len(seq)-cut][cap+1-i]))

pm = []
for m in (2,3,4,5):
    aa = ([path(m,j,27) for j in range(3,29-m)] if m%2 else
          [path(m,3,j) for j in range(m+2,28)])
    pm.extend(neg(x) for x in aa)
assert len(pm)==90
B = thresholds(overlap,15)
Kt = thresholds(K.values(),17)
qt = thresholds([AND(K[j],neg(G[j])) for j in M],17)
add(neg(Kt[17])); add(qt[1])
# This run tests precisely the six still-open b strata; each is
# separately selected below. The cutoff on F+2m is valid on their union.
add(B[5]); add(neg(B[11]))
Mcount = total(pm,7)
joint = total(miss+pm+pm,14)
add(-joint[14])

# Peel from the OTHER end of each AP9 in the full 28-vertex graph.
# A survivor after seven rounds can be traced through nested edges
# back to an outermost left endpoint. At round t count every nonempty
# column (odd) or row (even). The missing anchors sum exactly to
# 168-|blue full| = |K\G|+m, m the middle first-four-round deficit.
layer = {ab:neg(x) for ab,x in r.items()}
outermiss = []
for rnd in range(1,8):
    lower,upper = 1+rnd//2,28-(rnd-1)//2
    nxt = {}
    if rnd%2:
        groups = [[(i,j) for i in range(lower,j)] for j in range(lower+1,upper+1)]
    else:
        groups = [[(i,j) for j in range(upper,i,-1)] for i in range(lower,upper)]
    assert len(groups)==28-rnd
    for group in groups:
        seen = False
        for ab in group:
            x = layer.get(ab,False)
            nxt[ab] = AND(x,seen)
            seen = gate(seen,x,True)
        outermiss.append(neg(seen))
    layer = nxt
for x in layer.values(): add(neg(x))
# Some misses are constants because of the canonical rows.
offset = sum(x is True for x in outermiss)
Om = total([x for x in outermiss if type(x) is int],15)
for q in range(1,14):
    for m in range(8):
        lim = q+m-offset
        if lim<0: add(qt[q+1],Mcount[m])
        elif lim<len(Om): add(qt[q+1],Mcount[m],-Om[lim])
for b in range(5,11):
    for k in range(8,17):
        for q in range(1,13):
            lim = k+2*b-20-2*q
            guard = [B[b+1],Kt[k+1],neg(qt[q])]
            if lim<0: add(*guard)
            elif lim<len(joint): add(*guard,-joint[lim])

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
    for m in (6,8):
        H[m] = set()
        for u in combinations(range(3,29),m):
            w = [u[-1-k//2] if k%2==0 else u[k//2] for k in range(m)]
            if all(not A[x][y] for x,y in zip(w,w[1:])): H[m].add(u[-1])
    p = min((j for j in H[6] if not A[2][j]),default=None)
    print("MC4",red,"/",comb(28,4),"AP9",ap,"/",comb(28,9),
          "H6/H8",sorted(H[6]),sorted(H[8]),"p",p,flush=True)
    assert red==sum(ap)==0 and p==28

print("p=28 b=5..10; vars/clauses",nv,len(C),"fixed outer misses",offset,flush=True)
dead = set()
with Solver(name="mcb",bootstrap_with=C) as s:
    found = False
    for sec in (2,8,25,55):
        for b in (5,10,6,9,7,8):
            left = 250-(monotonic()-start)
            if b in dead or left<=0: continue
            tm = Timer(min(sec,left),s.interrupt)
            tm.start()
            try:
                ans = s.solve_limited(assumptions=[B[b],-B[b+1]],expect_interrupt=True)
            finally:
                tm.cancel(); tm.join(); s.clear_interrupt()
            if ans is True:
                print("SAT b",b,flush=True)
                verify(s.get_model()); found=True; break
            if ans is False:
                core = s.get_core()
                if core is not None: s.add_clause([-x for x in core])
                dead.add(b)
                print("UNSAT b",b,flush=True)
        print("pass",sec,"refuted",sorted(dead),"conflicts",s.accum_stats()["conflicts"],
              flush=True)
        if found or len(dead)==6 or monotonic()-start>=250: break
    print("p=28 open b values",sorted(set(range(5,11))-dead),"elapsed",
          round(monotonic()-start,1),flush=True)
```
