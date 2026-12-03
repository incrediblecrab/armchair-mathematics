```python
from itertools import combinations
from functools import cache
from threading import Timer
from time import monotonic
from math import comb
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

# Resolve the none branch without two free rows. In this branch both
# rows can be made red exactly to H6: H8 is contained in H6, and the
# original red neighbourhood of 2 contains H6 and has no D-edge.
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
    if y is False or old is True: return old
    if old is False and y is True: return x
    z = new()
    add(neg(old),z); add(-x,neg(y),z)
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

# A red a-b-c forbids any common red neighbour of a,c outside
# [a,c]; for the twins this is exactly "not both a,c in H6".
for a,c in pairs:
    if c-a<2: continue
    z = new()
    add(-z,neg(h[a]),neg(h[c]))
    for b in range(a+1,c):
        add(-E[a,b],-E[b,c],z)
    for b in range(3,a):
        add(-z,-E[b,a],-E[b,c])
    for b in range(c+1,29):
        add(-z,-E[a,b],-E[c,b])
for a,b,c,d in combinations(S,4):
    add(-E[a,b],-E[b,c],-E[c,d],-E[a,d])

def thresholds(xs,cap):
    t = [True]+[False]*cap
    for x in xs:
        if x is not False:
            t = [True]+[gate(t[i],x,t[i-1]) for i in range(1,cap+1)]
    return t

def atmost(xs,bound,guard=True):
    global nv
    if guard is False or len(xs)<=bound: return
    f = CardEnc.atmost(xs,bound,top_id=nv,encoding=EncType.seqcounter)
    nv = max(nv,f.nv)
    for cl in f.clauses: add(neg(guard),*cl)

H = thresholds(h.values(),17)
G = thresholds(g.values(),17)
# S\H6 has no right AP6. On w vertices avoiding that path, four
# inward peelings delete at most 4w-10 blue edges. Red degrees there
# are <=10 (two blue cliques of size <=5). Already w=18 is impossible.
add(H[9]); add(neg(H[17]))

# A source/sink bit at b for red neighbours in H6: they cannot occur
# on both sides of b, even if b itself is outside H6.
side = {j:new() for j in S}
for a,b in pairs:
    add(-E[a,b],neg(h[b]),side[a])
    add(-E[a,b],neg(h[a]),-side[b])
for sign in (1,-1):
    xs = []
    for j in S:
        if h[j] is False: continue
        x = new()
        add(-x,h[j]); add(-x,sign*side[j]); add(x,-h[j],-sign*side[j])
        xs.append(x)
        prev = thresholds(xs[:-1],7) if len(xs)>7 else None
        if prev is not None: add(-x,neg(prev[7]),g[j])
    atmost(xs,8)

# With twin rows, a red neighbour of the twins has suffix red degree
# <=13: in its two blue neighbour-cliques the one containing vertex 2
# has at most 7 vertices (otherwise 6 suffix vertices give a hit).
# If the twins are in different classes, the same bound still holds.
for a in S:
    inc = [E[min(a,b),max(a,b)] for b in S if b!=a]
    atmost(inc,16); atmost(inc,13,h[a])

# If d=|H6|, t=|H8|, inward peeling of the suffix uses at most
# 25+24+23+22+d+20+t=114+d+t edges: at rounds 5 and 7 only
# columns witnessing a right AP6 and AP8, respectively, remain.
# Total blue <=167-d+t. Red degree deficits below 16 sum to at least
# 2(16-d)+d, so total blue >=170-d/2. Thus 2t >= d+6.
for d in range(9,17):
    add(neg(H[d]),G[(d+7)//2])

def verify(model):
    pos = set(model)
    A = [[False]*29 for _ in range(29)]
    for (a,b),v in E.items():
        A[a][b] = A[b][a] = v in pos
    for j in S:
        for u in (1,2): A[u][j] = A[j][u] = h[j] is not False and h[j] in pos
    print("HEX"," ".join(format(sum(int(A[a][b])<<(b-a-1)
          for b in range(a+1,29)),"x") for a in range(1,29)),flush=True)
    red = sum(A[a][b] and A[b][c] and A[c][d] and A[a][d]
              for a,b,c,d in combinations(range(1,29),4))
    ap = [0,0,0]
    for a,b,c,d,e,f,g0,h0,i in combinations(range(1,29),9):
        if not (A[a][i] or A[b][i] or A[b][h0] or A[c][h0] or
                A[c][g0] or A[d][g0] or A[d][f] or A[e][f]):
            ap[int(a<=2)+int(b<=2)] += 1
    for m,vs in ((6,h),(8,g)):
        endpoints = set()
        for t in combinations(S,m):
            w = [t[-1-i//2] if i%2==0 else t[i//2] for i in range(m)]
            if all(not A[x][y] for x,y in zip(w,w[1:])): endpoints.add(t[-1])
        assert endpoints=={j for j in S if vs[j] is not False and vs[j] in pos}
        print("H",m,sorted(endpoints),flush=True)
    print("red MC4",red,"/",comb(28,4),"blue AP9",ap,"/",comb(28,9),flush=True)
    assert red==sum(ap)==0

def timed(s,ass,t):
    tm = Timer(max(.01,t),s.interrupt)
    tm.start()
    try: return s.solve_limited(assumptions=ass,expect_interrupt=True)
    finally:
        tm.cancel(); tm.join(); s.clear_interrupt()

print("none branch, all suffix edges free:",nv,"variables",len(C),"clauses",flush=True)
dead = set()
cells = [(d,t) for d in (9,16,10,15,11,14,12,13) for t in range((d+7)//2,d+1)]
with Solver(name="mcb",bootstrap_with=C) as s:
    sat = False
    for limit in (.6,2.4,12):
        for d,t in cells:
            if (d,t) in dead or monotonic()-start>=247: continue
            ass = [H[d],-H[d+1],G[t],-G[t+1]]
            ans = timed(s,ass,min(limit,247-(monotonic()-start)))
            if ans is True:
                print("SAT cell",d,t,flush=True)
                verify(s.get_model()); sat=True; break
            if ans is False:
                core = s.get_core()
                print("UNSAT cell d,t",d,t,"core",core,flush=True)
                if core is not None: s.add_clause([-x for x in core])
                dead.add((d,t))
        print("cell pass",limit,"refuted",len(dead),"of",len(cells),
              "conflicts",s.accum_stats()["conflicts"],flush=True)
        if sat or len(dead)==len(cells): break
    print("proved by solver",sorted(dead),"unresolved",len(cells)-len(dead)-int(sat),
          "elapsed",round(monotonic()-start,2),flush=True)
```
