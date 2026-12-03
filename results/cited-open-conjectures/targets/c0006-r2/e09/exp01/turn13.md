```python
from itertools import combinations
from functools import cache
from hashlib import sha256
from threading import Timer
from time import monotonic
from math import comb
from pysat.card import ITotalizer
from pysat.solvers import Solver

# Use the verified 27-colouring to order, not truncate, the two-row
# search. A single symbolic instance covers deleting ANY two parent
# vertices and inserting one free vertex ANYWHERE in the 26-suffix.
# The two new rows are always free. Dropping the edit bound altogether
# recovers all suffixes and all p branches.
start = monotonic()
parent = [int(x,16) for x in
          "1253f80 1efe000 69efe0 7ffe80 1a7ff8 1fff80 fffc0 34fff 3fec0 1ffe0 fff0 7f00 3fb0 1fc0 fe0 4b0 258 12c 96 4b 0 0 0 0 0 0 0".split()]
assert len(parent)==27
V = range(1,29)
S = range(3,29)
E = {ab:i+1 for i,ab in enumerate(combinations(V,2))}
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

h = {j:path(6,3,j) for j in S}
g = {j:path(8,3,j) for j in S}
add(-E[1,2])
for a,b in combinations(S,2): add(E[a,b],neg(path(8,a+1,b)))
for a,b,c,d in combinations(S,4):
    add(-E[a,b],-E[b,c],-E[c,d],-E[a,d])
z = {j:new() for j in S}
for j in S:
    for u in (1,2):
        add(neg(g[j]),E[u,j])
        add(-z[j],-E[u,j])
for a,c in combinations(S,2):
    if c-a<2: continue
    d = new()
    for b in range(a+1,c): add(-E[a,b],-E[b,c],d)
    for b in range(3,a): add(-d,-E[b,a],-E[b,c])
    for b in range(c+1,29): add(-d,-E[a,b],-E[c,b])
    for u in (1,2): add(-d,-E[u,a],-E[u,c])
    add(-d,neg(g[a]),z[c]); add(-d,neg(g[c]),z[a])
P = {}
seen = False
for j in S:
    hit = gate(False,h[j],-E[2,j])
    if j>=8: P[j] = gate(False,hit,neg(seen))
    add(neg(seen),E[1,j],E[2,j])
    add(neg(seen),-z[j])
    seen = gate(seen,hit,True)
P[None] = -seen
add(*P.values())
base = len(C)

# An increasing 25-subset of [27] is uniquely i -> i+d_i,
# d_i nondecreasing in {0,1,2}. Similarly i -> 3+i+s_i with
# s_i nondecreasing in {0,1} enumerates the 25-subsets of S.
Q = range(25)
delta = [[new() for _ in range(3)] for i in Q]
skip = [new() for i in Q]
for i in Q:
    add(*delta[i])
    for x,y in combinations(delta[i],2): add(-x,-y)
    if i:
        add(-skip[i-1],skip[i])
        for a,b in combinations(range(3),2):
            add(-delta[i-1][b],-delta[i][a])

edits = []
def parentred(a,b):
    return bool((parent[a]>>(b-a-1))&1)

for i,j in combinations(Q,2):
    t = new()
    for cond,x in (([skip[j]],E[3+i,3+j]),
                   ([-skip[i]],E[4+i,4+j]),
                   ([skip[i],-skip[j]],E[3+i,4+j])):
        add(*cond,-t,x); add(*cond,t,-x)
    f = new()
    edits.append(f)
    for di in range(3):
        for dj in range(di,3):
            # f need only upper-bound the actual mismatch.
            add(-delta[i][di],-delta[j][dj],
                t if parentred(i+di,j+dj) else -t,f)
it = ITotalizer(lits=edits,ubound=16,top_id=nv)
nv = it.top_id
C.extend(it.cnf.clauses)
rhs = list(it.rhs)
it.delete()

def verify(model):
    pos = set(model)
    A = [[False]*29 for _ in range(29)]
    for (a,b),i in E.items(): A[a][b]=A[b][a]=i in pos
    print("HEX"," ".join(format(sum(int(A[a][b])<<(b-a-1)
        for b in range(a+1,29)),"x") for a in V),flush=True)
    red = sum(A[a][b] and A[b][c] and A[c][d] and A[a][d]
              for a,b,c,d in combinations(V,4))
    ap = [0]*3
    for a,b,c,d,e,f,g0,h0,i in combinations(V,9):
        if not (A[a][i] or A[b][i] or A[b][h0] or A[c][h0] or
                A[c][g0] or A[d][g0] or A[d][f] or A[e][f]):
            ap[int(a<=2)+int(b<=2)] += 1
    H = {}
    for m in (6,8):
        H[m] = set()
        for u in combinations(S,m):
            w = [u[-1-k//2] if k%2==0 else u[k//2] for k in range(m)]
            if all(not A[x][y] for x,y in zip(w,w[1:])): H[m].add(u[-1])
    p = min((j for j in H[6] if not A[2][j]),default=None)
    print("MC4",red,"of",comb(28,4),"AP9",ap,"of",comb(28,9),
          "H6/H8",sorted(H[6]),sorted(H[8]),"least p",p,flush=True)
    assert red==sum(ap)==0 and not A[1][2] and P[p] in pos
    if delta[0][0] in pos or delta[0][1] in pos or delta[0][2] in pos:
        a = [i+next(t for t,x in enumerate(delta[i]) if x in pos) for i in Q]
        b = [3+i+(skip[i] in pos) for i in Q]
        dist = sum(parentred(a[i],a[j])!=A[b[i]][b[j]] for i,j in combinations(Q,2))
        print("deleted parent vertices",sorted(set(range(1,28))-{x+1 for x in a}),
              "free suffix vertex",sorted(set(S)-set(b)),"actual edits",dist,flush=True)

def timed(s,ass,t):
    tm = Timer(max(.01,t),s.interrupt)
    tm.start()
    try: return s.solve_limited(assumptions=ass,expect_interrupt=True)
    finally: tm.cancel(); tm.join(); s.clear_interrupt()

print("unrestricted two-row clauses",base,"branches",len(P),
      "placement pairs",comb(27,25)*comb(26,25),"compared/free coloured edges",
      len(edits),len(E)-len(edits)-1,"augmented CNF",nv,len(C),flush=True)
dead = set()
found = False
with Solver(name="mcb",bootstrap_with=C) as s:
    for radius,sec in ((0,18),(1,12),(2,15),(4,18),(8,20),(16,25),(0,14),(1,12)):
        if any(d>=radius for d in dead): continue
        ans = timed(s,[-rhs[radius]],sec)
        print("all placements radius",radius,
              {True:"SAT",False:"UNSAT",None:"UNKNOWN"}[ans],
              "cumulative conflicts",s.accum_stats()["conflicts"],flush=True)
        if ans is True:
            verify(s.get_model()); found=True; break
        if ans is False: dead.add(radius)

# Reproduce the strongest completed family exclusion as a standalone
# proof with no assumptions. A timeout is not counted as a certificate.
if dead and not found:
    radius = max(dead)
    F = C+[[-rhs[radius]]]
    dg = sha256(f"p cnf {nv} {len(F)}\n".encode())
    for cl in F: dg.update((" ".join(map(str,cl))+" 0\n").encode())
    with Solver(name="mcb",bootstrap_with=F,with_proof=True) as s:
        ans = timed(s,[],min(48,max(1,190-(monotonic()-start))))
        print("standalone radius",radius,"answer",ans,"CNF SHA256",dg.hexdigest(),flush=True)
        if ans is False:
            proof = s.get_proof()
            dg = sha256()
            for line in proof: dg.update((line+"\n").encode())
            print("proof lines",len(proof),"SHA256",dg.hexdigest(),flush=True)
            with Solver(name="g4",bootstrap_with=F) as checker:
                reached = False
                count = 0
                for line in proof:
                    if line.startswith("d "): continue
                    cl = list(map(int,line.split()))
                    assert cl.pop()==0
                    ok,_ = checker.propagate(assumptions=[-x for x in cl])
                    if ok: break
                    checker.add_clause(cl)
                    count += 1
                    if not cl: reached=True; break
                    if count%2048==0 and monotonic()-start>215: break
                print("independent RUP additions",count,"empty clause",reached,flush=True)

# Drop not just the bound but the entire embedding circuit. Try the
# 22 exact branches with no parent constraint. Warm phases are only
# preferences for the 300 inherited edges; no colour is assumed.
if not found:
    order = [8,28,9,27,10,26,11,25,12,24,13,23,14,22,15,21,16,20,17,19,18,None]
    with Solver(name="mcb",bootstrap_with=C[:base]) as s:
        for i,p in enumerate(order):
            gap = (11*i+7)%26
            hint = [j for j in S if j!=3+gap]
            s.set_phases([E[a,b] if parentred(2+x,2+y) else -E[a,b]
                          for (x,a),(y,b) in combinations(enumerate(hint),2)])
            left = 255-(monotonic()-start)
            if left<=0: break
            ans = timed(s,[P[p]],left/(len(order)-i))
            print("unrestricted p",p,{True:"SAT",False:"UNSAT",None:"UNKNOWN"}[ans],
                  flush=True)
            if ans is True: verify(s.get_model()); found=True; break
print("verified 28 witness",found,"largest excluded edit radius",
      max(dead,default=None),"elapsed",round(monotonic()-start,1),flush=True)
```
