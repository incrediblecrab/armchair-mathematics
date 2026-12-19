```python
from itertools import combinations
from functools import cache
from hashlib import sha256
from threading import Timer
from time import monotonic
from math import comb
from pysat.card import ITotalizer
from pysat.solvers import Solver

# Last unresolved p=none cell: |H6|=13, |H8|=12, no missing peel anchors.
# Split the five unused red-neighbour slots by arc direction. Every red
# suffix edge uses exactly one incoming and exactly one outgoing slot.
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

def step(t,x):
    return [True]+[gate(t[k],x,t[k-1]) for k in range(1,len(t))]

def thresholds(xs,cap):
    t = [True]+[False]*cap
    for x in xs: t = step(t,x)
    return t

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
for m in (2,3,4,5,7):
    for j in range(3,30-m):
        add(path(m,j,28) if m%2 else path(m,3,j+m-1))
H,G = thresholds(h.values(),14),thresholds(g.values(),13)
add(H[13]); add(-H[14]); add(G[12]); add(-G[13])
seen = False
for j in S:
    # Inner six vertices of a right AP8 witness an earlier H6.
    # Since only one H6 is not H8, that one is exactly the first H6.
    add(neg(g[j]),seen)
    add(neg(seen),neg(h[j]),g[j])
    seen = gate(seen,h[j],True)

for a,b in E: add(E[a,b],neg(path(8,a+1,b)))
for a,b,c,d in combinations(S,4):
    add(-E[a,b],-E[b,c],-E[c,d],-E[a,d])
for a,b,c in combinations(S,3):
    add(neg(h[a]),-E[a,b],-E[b,c],neg(h[c]))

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
    no_tri = (neg(r[a,b]),neg(r[b,c]),neg(r[a,c]))
    for x,y,z in ((a,b,c),(b,c,a),(c,a,b)):
        add(*no_tri,arc[x,y])
        yz = r[min(y,z),max(y,z)]
        add(neg(arc[x,y]),neg(arc[x,z]),neg(yz))
        add(neg(arc[y,x]),neg(arc[z,x]),neg(yz))
side = {a:new() for a in S}
for a,b in E:
    add(-E[a,b],neg(h[b]),side[a])
    add(-E[a,b],neg(h[a]),-side[b])

def total(xs,cap):
    global nv
    obj = ITotalizer(lits=xs,ubound=cap,top_id=nv)
    nv = obj.top_id
    C.extend(obj.cnf.clauses)
    out = list(obj.rhs)
    obj.delete()
    return out

miss = [[],[]]
for v in T:
    for s in (0,1):
        get = lambda j: arc[(v,j) if s==0 else (j,v)]
        twin = False if v==2 else get(2)
        t = [True]+[False]*8
        pre = {}
        for j in S:
            x = False if v==j else get(j)
            pre[j] = t
            add(neg(t[8]),neg(x))
            add(neg(t[5]),neg(x),neg(twin))
            add(neg(t[5]),neg(x),h[j])
            add(neg(t[7]),neg(x),g[j])
            for a in range(3,j-4):
                if a==v: continue
                xa = get(a)
                for k in (1,2):
                    add(neg(xa),pre[a][k],neg(t[k+4]),E[a,j],h[j])
                    add(neg(xa),pre[a][k],neg(t[k+6]),E[a,j],g[j])
                if a<j-6:
                    add(neg(t[7]),neg(x),E[a,j],pre[a+1][1])
            t = step(t,x)
        if v==2: continue
        for k in range(1,9):
            if k<=5:
                miss[s].append(neg(t[k]))
            else:
                q = new()
                add(twin,t[k],q); add(-q,neg(twin)); add(-q,neg(t[k]))
                miss[s].append(q)

# Exactly 186 suffix red edges: 325-(114+13+12). A direction with
# b short classes has unused capacity 26*8-3b-186 = 22-3b.
# There are 13 short classes in total, so their two counts are 6,7.
for s in (0,1):
    short = [arc[j,2] if s==0 else arc[2,j] for j in S]
    b = thresholds(short,8)
    add(b[6]); add(neg(b[8]))
    lim = total(miss[s],4)
    add(-lim[4]); add(neg(b[7]),-lim[1])
    for i,j in combinations(range(len(miss[s])),2):
        # If b=7, even two individual missing slots are impossible.
        # The totalizer already enforces this; only add within-class pairs.
        if i//8==j//8: add(neg(b[7]),-miss[s][i],-miss[s][j])

def verify(model):
    pos = set(model)
    A = [[False]*29 for _ in range(29)]
    for (a,b),x in E.items(): A[a][b] = A[b][a] = x in pos
    for j in S:
        for u in (1,2): A[u][j] = A[j][u] = h[j] is not False and h[j] in pos
    print("HEX"," ".join(format(sum(int(A[a][b])<<(b-a-1)
          for b in range(a+1,29)),"x") for a in range(1,29)),flush=True)
    red = sum(A[a][b] and A[b][c] and A[c][d] and A[a][d]
              for a,b,c,d in combinations(range(1,29),4))
    ap = [0]*3
    for a,b,c,d,e,f,g0,h0,i in combinations(range(1,29),9):
        if not (A[a][i] or A[b][i] or A[b][h0] or A[c][h0] or
                A[c][g0] or A[d][g0] or A[d][f] or A[e][f]):
            ap[int(a<=2)+int(b<=2)] += 1
    Hm = {}
    for m in (6,8):
        Hm[m] = set()
        for u in combinations(S,m):
            w = [u[-1-k//2] if k%2==0 else u[k//2] for k in range(m)]
            if all(not A[x][y] for x,y in zip(w,w[1:])): Hm[m].add(u[-1])
    print("MC4",red,"/",comb(28,4),"AP9",ap,"/",comb(28,9),
          "H6/H8",sorted(Hm[6]),sorted(Hm[8]),flush=True)
    assert red==sum(ap)==0 and not any(not A[2][j] for j in Hm[6])

digest = sha256()
digest.update(f"p cnf {nv} {len(C)}\n".encode())
for cl in C: digest.update((" ".join(map(str,cl))+" 0\n").encode())
print("target cell CNF",nv,len(C),digest.hexdigest(),flush=True)
# Unconditional, proof-producing solve: no proof depends on assumptions
# or on any earlier turn's learned clauses.
with Solver(name="mcb",bootstrap_with=C,with_proof=True) as s:
    tm = Timer(max(1,213-(monotonic()-start)),s.interrupt)
    tm.start()
    try: ans = s.solve_limited(expect_interrupt=True)
    finally:
        tm.cancel(); tm.join(); s.clear_interrupt()
    print("cell (13,12,0)",{True:"SAT",False:"UNSAT",None:"UNKNOWN"}[ans],
          "conflicts",s.accum_stats()["conflicts"],"seconds",round(monotonic()-start,1),
          flush=True)
    if ans is True:
        verify(s.get_model())
    elif ans is False:
        proof = s.get_proof()
        dig = sha256()
        for line in proof: dig.update((line+"\n").encode())
        print("proof lines",len(proof),"SHA256",dig.hexdigest(),flush=True)
        # Recheck additions by reverse unit propagation in a different
        # solver, ignoring deletions (which only weakens the producer).
        with Solver(name="g4",bootstrap_with=C) as chk:
            count = 0
            finished = False
            for line in proof:
                if line.startswith("d "): continue
                xs = list(map(int,line.split()))
                assert xs.pop()==0
                ok,_ = chk.propagate(assumptions=[-x for x in xs])
                if ok:
                    print("non-RUP addition at",count+1,flush=True)
                    break
                chk.add_clause(xs)
                count += 1
                if not xs:
                    finished = True
                    break
                if count%2048==0 and monotonic()-start>276: break
            print("independently RUP-checked additions",count,
                  "reached empty clause",finished,flush=True)
```
