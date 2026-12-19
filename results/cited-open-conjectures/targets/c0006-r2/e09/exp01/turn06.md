```python
from itertools import combinations, product
from functools import cache
from threading import Timer
from time import monotonic
from math import comb
from pysat.solvers import Solver

start = monotonic()
N = 28
V = range(1,N+1)
S = range(3,N+1)
pairs = list(combinations(V,2))
E = {ab:i+1 for i,ab in enumerate(pairs)}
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

@cache
def path(m,a,b):
    if b-a+1<m: return False
    if m==1: return True
    if m%2:
        old,inner = path(m,a,b-1),path(m-1,a+1,b)
    else:
        old,inner = path(m,a+1,b),path(m-1,a,b-1)
    x = -E[a,b]
    if old is False and inner is True: return x
    q = new()
    add(neg(old),q); add(-x,neg(inner),q)
    add(-q,old,x); add(-q,old,inner)
    if m>=3: add(-q,path(m-2,a,b))
    return q

h = {j:path(6,3,j) for j in S}
k = {j:path(8,3,j) for j in S}
add(-E[1,2])
for a,b in combinations(S,2):
    add(E[a,b],neg(path(8,a+1,b)))
for j in S:
    for u in (1,2):
        add(E[u,j],neg(k[j]))
D = {}
Z = {j:new() for j in S}
for j in S:
    for u in (1,2): add(-Z[j],-E[u,j])
for a,c in combinations(S,2):
    if c-a<2: continue
    d = D[a,c] = new()
    for b in range(a+1,c):
        add(-E[a,b],-E[b,c],d)
    for b in S:
        if b<a: add(-d,-E[b,a],-E[b,c])
        if b>c: add(-d,-E[a,b],-E[c,b])
    for u in (1,2): add(-d,-E[u,a],-E[u,c])
    add(-d,neg(k[a]),Z[c]); add(-d,neg(k[c]),Z[a])
for a,b,c,d in combinations(S,4):
    add(-E[a,b],-E[b,c],-E[c,d],-E[a,d])

P = {}
seen = False
for j in S:
    hit = new()
    add(-hit,h[j]); add(-hit,-E[2,j]); add(hit,neg(h[j]),E[2,j])
    if j>=8:
        q = P[j] = new()
        add(-q,hit); add(-q,neg(seen)); add(q,-hit,seen)
    add(neg(seen),E[1,j],E[2,j])
    add(neg(seen),-Z[j])
    nxt = new()
    add(neg(seen),nxt); add(-hit,nxt); add(-nxt,seen,hit)
    seen = nxt
P[None] = -seen
add(*P.values())

def ap(t):
    a,b,c,d,e,f,g,h,i = t
    return (E[a,i],E[b,i],E[b,h],E[c,h],E[c,g],E[d,g],E[d,f],E[e,f])

# Short-span copies assist propagation but remove no feasible suffix.
for lo in range(1,21):
    for rest in combinations(range(lo+1,min(29,lo+12)),8):
        add(*ap((lo,)+rest))

def verify(model):
    pos = set(model)
    A = [[False]*29 for _ in range(29)]
    for (a,b),i in E.items():
        A[a][b] = A[b][a] = i in pos
    print("HEX"," ".join(format(sum(int(A[a][b])<<(b-a-1)
        for b in range(a+1,29)),"x") for a in V),flush=True)
    red = sum(A[a][b] and A[b][c] and A[c][d] and A[a][d]
              for a,b,c,d in combinations(V,4))
    blue = [0]*3
    for a,b,c,d,e,f,g,h,i in combinations(V,9):
        if not (A[a][i] or A[b][i] or A[b][h] or A[c][h] or
                A[c][g] or A[d][g] or A[d][f] or A[e][f]):
            blue[int(a<=2)+int(b<=2)] += 1
    H = {}
    for m in (6,8):
        H[m] = set()
        for t in combinations(S,m):
            w = [t[-1-i//2] if i%2==0 else t[i//2] for i in range(m)]
            if all(not A[x][y] for x,y in zip(w,w[1:])):
                H[m].add(t[-1])
    p = min((j for j in H[6] if not A[2][j]),default=None)
    print("MC4",red,"of",comb(28,4),"AP9",blue,"of",comb(28,9),
          "H6/H8",sorted(H[6]),sorted(H[8]),"p",p,flush=True)
    assert red==sum(blue)==0 and P[p] in pos and not A[1][2]

# Use the new 27-witness only to choose which cubes to try first.
old = [int(x,16) for x in
       "1253f80 1efe000 69efe0 7ffe80 1a7ff8 1fff80 fffc0 34fff 3fec0 1ffe0 fff0 7f00 3fb0 1fc0 fe0 4b0 258 12c 96 4b 0 0 0 0 0 0 0".split()]
blocks = []
for j in range(27):
    if not blocks or any(old[i] & (1<<(j-i-1)) for i in blocks[-1]):
        blocks.append([])
    blocks[-1].append(j)
target = tuple(map(len,blocks))
print("27-witness greedy initial blue intervals",target,flush=True)

vectors = [s for s in product(range(4,9),repeat=4) if sum(s)==28]
if len(target)==4:
    vectors.sort(key=lambda s:sum(abs(x-y) for x,y in zip(s,target)))
assert len(vectors)==35

def cube(sizes):
    block = [t for t,size in enumerate(sizes) for _ in range(size)]
    blue = [-E[a,b] for a,b in pairs if block[a-1]==block[b-1]]
    opposite = [E[a,b] for a,b in pairs if block[b-1]-block[a-1]==2]
    return blue,opposite

# In a four-interval blue cube every red MC4 must be transversal,
# hence an opposite-interface edge is never used by it. Making all
# opposite edges red is WLOG for this cube, across the UNION of p's.
# The learned negation of the blue cube therefore also holds in the
# unrestricted search. No p-specific conclusion uses this recolouring.
def timed(s,ass,t):
    tm = Timer(max(.02,t),s.interrupt)
    tm.start()
    try:
        return s.solve_limited(assumptions=ass,expect_interrupt=True)
    finally:
        tm.cancel(); tm.join(); s.clear_interrupt()

print("unrestricted",nv,"variables",len(C),"clauses",len(P),"least-p branches",flush=True)
with Solver(name="mcb",bootstrap_with=C) as s:
    rejected = set()
    small = []
    found = False
    for seconds in (.65,2.5,6):
        for vec in vectors:
            if vec in rejected or monotonic()-start>=140: continue
            blues,opposite = cube(vec)
            ass = blues+opposite
            s.set_phases(ass)
            ans = timed(s,ass,seconds)
            if ans is True:
                verify(s.get_model()); found=True; break
            if ans is False:
                core = s.get_core()
                assert core is not None
                core = tuple(core)
                small.append(len(core))
                s.add_clause([-x for x in core])
                s.add_clause([-x for x in blues])
                rejected.add(vec)
        print("cube probes at",seconds,"s: refuted",len(rejected),"of",len(vectors),
              "min signed assumption core",min(small,default=None),flush=True)
        if found or len(rejected)==35: break
    print("refuted interval cubes",sorted(rejected),flush=True)

    # Now drop ALL interval and interface assumptions. Also measure
    # unconditional progress in the exact requested least-p split.
    dead = []
    if not found:
        order = [None,28,8,27,9,26,10,25,11,24,12,23,13,22,14,21,15,20,16,19,17,18]
        for idx,p in enumerate(order):
            left = 250-(monotonic()-start)
            if left<=0: break
            ans = timed(s,[P[p]],left/(len(order)-idx))
            print("unrestricted p",p,{None:"UNKNOWN",False:"UNSAT",True:"SAT"}[ans],
                  flush=True)
            if ans is True:
                verify(s.get_model()); found=True; break
            if ans is False: dead.append(p)
    print("unrestricted UNSAT p's",dead,"verified witness",found,
          "conflicts",s.accum_stats()["conflicts"],flush=True)
```
