```python
from itertools import combinations
from functools import cache
from threading import Timer
from time import monotonic
from math import comb
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

V = tuple(range(1, 29))
S = V[2:]
pairs = list(combinations(V, 2))
E = {ab: i for i, ab in enumerate(pairs, 1)}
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

def e(a, b):
    return E[min(a, b), max(a, b)]

def gate(old, x, inner):
    # old OR (x AND inner)
    if old is True or inner is False:
        return old
    if old is False and inner is True:
        return x
    q = new()
    add(neg(old), q)
    add(-x, neg(inner), q)
    add(-q, old, x)
    add(-q, old, inner)
    return q

@cache
def path(m, a, b):
    if b-a+1 < m:
        return False
    if m == 1:
        return True
    if m % 2:
        old, inner = path(m, a, b-1), path(m-1, a+1, b)
    else:
        old, inner = path(m, a+1, b), path(m-1, a, b-1)
    q = gate(old, -e(a, b), inner)
    if m >= 3:
        add(neg(q), path(m-2, a, b))
    return q

h6 = {j: path(6, 3, j) for j in S}
h8 = {j: path(8, 3, j) for j in S}
for a, b in combinations(S, 2):
    add(e(a,b), neg(path(8, a+1, b)))
for j in S:
    for u in (1, 2):
        add(e(u,j), neg(h8[j]))
add(-e(1,2))
for a,b,c,d in combinations(S,4):
    add(-e(a,b),-e(b,c),-e(c,d),-e(a,d))
for a,b,c in combinations(S,3):
    for u in (1,2):
        add(-e(u,a),-e(a,b),-e(b,c),-e(u,c))

def used(a,b,lo,m,right):
    if a < lo:
        return False
    t = [m-i//2 if (i%2==0)==right else 1+i//2 for i in range(m)]
    for x,y in zip(t,t[1:]):
        x,y = sorted((x,y))
        if a-lo >= x-1 and b-a >= y-x and 28-b >= m-y:
            return True
    return False

inert = [(a,b) for a,b in pairs if not (
    used(a,b,1,9,False) or used(a,b,3,6,True) or used(a,b,3,8,True)
    or (a==2 and b>=8))]
for ab in inert:
    add(-E[ab])

# Orient every red edge so every red triangle is oriented in cyclic order.
# Opposite orientation requirements on an edge give a red ordered MC4.
arc = {}
for (a,b),r in E.items():
    x,y = arc[a,b],arc[b,a] = new(),new()
    add(-x,r)
    add(-y,r)
    add(-x,-y)
    add(-r,x,y)
for a,b,c in combinations(V,3):
    for x,y,z in ((a,b,c),(b,c,a),(c,a,b)):
        add(-e(x,y),-e(y,z),-e(z,x),arc[x,y])
        add(-arc[x,y],-arc[x,z],-e(y,z))
        add(-arc[y,x],-arc[z,x],-e(y,z))

# Each in/out class is a blue clique, hence has size <= 8. Track its
# exact prefix sizes. Its sixth/eighth suffix member witnesses H6/H8.
deficits = []
sizes = {}
for v in V:
    for side in (0,1):
        prev = [True]+[False]*8
        for w in (*S,1,2):
            if w==v:
                continue
            x = arc[(v,w) if side==0 else (w,v)]
            add(-x,neg(prev[8]))
            if w>=3:
                add(-x,neg(prev[5]),h6[w])
                add(-x,neg(prev[7]),h8[w])
            prev = [True]+[gate(prev[k],x,prev[k-1]) for k in range(1,9)]
        sizes[v,side] = prev
        deficits.extend(neg(x) for x in prev[1:])
# Seven alternating peelings delete at most 27+...+21=168 blue
# edges: delete each column's leftmost blue edge, then each row's
# rightmost, alternating. Any survivor extends outwards to AP9.
# Thus sum over the 56 classes of (8 - class size) <= 448-2*210.
cut = CardEnc.atmost(deficits,28,top_id=nv,encoding=EncType.kmtotalizer)
nv = cut.nv
C.extend(cut.clauses)

def branch(p):
    n = len(C)
    for j in S:
        if p is None or j<p:
            add(neg(h6[j]),e(2,j))
            add(-e(2,j),h6[j])
            add(-e(1,j),h8[j])
        elif j==p:
            add(h6[j])
            add(-e(2,j))
            add(-e(1,j),h8[j])
        else:
            add(e(1,j),e(2,j))
            add(-e(1,j),-e(2,j),h8[j])
    out = C[n:]
    del C[n:]
    return out

def verify(model,p):
    reds = {lit for lit in model if 0 < lit <= len(E)}
    A = [[False]*29 for _ in range(29)]
    for (a,b),r in E.items():
        A[a][b] = A[b][a] = r in reds
    print("HEX", " ".join(format(sum(int(A[a][b])<<(b-a-1)
          for b in range(a+1,29)),"x") for a in V),flush=True)
    red = sum(A[a][b] and A[b][c] and A[c][d] and A[d][a]
              for a,b,c,d in combinations(V,4))
    blue = [0]*3
    for a,b,c,d,f,g,h,i,j in combinations(V,9):
        if not (A[a][j] or A[j][b] or A[b][i] or A[i][c] or
                A[c][h] or A[h][d] or A[d][g] or A[g][f]):
            blue[int(a<=2)+int(b<=2)] += 1
    H = {}
    for m in (6,8):
        H[m] = set()
        for t in combinations(S,m):
            order = [t[-1-k//2] if k%2==0 else t[k//2] for k in range(m)]
            if all(not A[x][y] for x,y in zip(order,order[1:])):
                H[m].add(t[-1])
    q = min((j for j in H[6] if not A[2][j]),default=None)
    print("red edges",len(reds),"MC4",red,"of",comb(28,4),
          "AP9 by new vertices",blue,"of",comb(28,9),
          "H6",sorted(H[6]),"H8",sorted(H[8]),"p",q,flush=True)
    assert red==sum(blue)==0 and p==q and not A[1][2]

P = [None,28,8,27,9,26,10,25,11,24,12,23,13,22,14,21,15,20,16,19,17,18]
# Use selectors so clauses learnt about the unrestricted suffix survive
# between branches; explicitly make the selectors an exhaustive split.
flags = {p:new() for p in P}
for p in P:
    C.extend([[-flags[p]]+cl for cl in branch(p)])
add(*flags.values())
for x,y in combinations(flags.values(),2):
    add(-x,-y)
print("vars",nv,"clauses",len(C),"inert",len(inert),"p branches",len(P),flush=True)
dead = set()
with Solver(name="mcb",bootstrap_with=C) as s:
    start = monotonic()
    for seconds in (2,7):
        for p in P:
            if p in dead or monotonic()-start>235:
                continue
            tm = Timer(seconds,s.interrupt)
            tm.start()
            before = s.accum_stats()["conflicts"]
            try:
                ans = s.solve_limited(assumptions=[flags[p]],expect_interrupt=True)
            finally:
                tm.cancel()
                tm.join()
                s.clear_interrupt()
            print("p",p,"result",ans,"conflicts",s.accum_stats()["conflicts"]-before,
                  flush=True)
            if ans is True:
                verify(s.get_model(),p)
                break
            if ans is False:
                dead.add(p)
        else:
            continue
        break
    print("UNSAT branches",sorted(str(x) for x in dead),
          "unresolved",len(P)-len(dead)-(ans is True),flush=True)
```
