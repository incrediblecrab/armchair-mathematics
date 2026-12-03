```python
from itertools import combinations
from functools import cache
from threading import Timer
from time import monotonic
from math import comb
from pysat.card import ITotalizer
from pysat.solvers import Solver

# Finite p=28 admits a second exact projection. On M=[3,27] let
# K=right AP6 maxima, G=right AP8 maxima, L=left AP7 minima.
# Make 1,2 twins red exactly to K, both blue to 28. Make 28 red
# exactly to L. Indeed, 2 was already red to K, neither 1 nor 2
# needs a red edge to 28, and a blue edge from 28 to a start in L
# would extend via 1,28. To justify the last assertion when 1-28
# was originally red, first make 1-28 blue: an AP9 using that edge
# would need 28 adjacent to a start of AP7, not necessarily ruled out.
# Therefore split by the ORIGINAL colour of 1-28. If red, retain it:
# the blue edge 2-28 serves instead as the least required predecessor
# of every start in L. Then 1-28 can safely be made blue: an AP9
# whose third vertex is 2 is ruled out by the K constraint. All
# projected red MC4s use at most one exceptional endpoint.
start = monotonic()
M = range(3,28)
T = range(2,29)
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

def AND(*xs):
    if any(x is False for x in xs): return False
    xs = [x for x in xs if x is not True]
    if not xs: return True
    if len(xs)==1: return xs[0]
    q = new()
    for x in xs: add(-q,x)
    add(q,*(neg(x) for x in xs))
    return q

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

K = {j:path(6,3,j) for j in M}
G = {j:path(8,3,j) for j in M}
L = {j:path(7,j,27) for j in M}
for a,b in E: add(E[a,b],neg(path(8,a+1,b)))
for a,b,c,d in combinations(M,4):
    add(-E[a,b],-E[b,c],-E[c,d],-E[a,d])
for a,b,c in combinations(M,3):
    for X in (K,L): add(neg(X[a]),-E[a,b],-E[b,c],neg(X[c]))

# 28 itself must belong to H6. Its first inner vertex is precisely
# a start of a left AP5 that is not in L.
add(*(AND(path(5,j,27),neg(L[j])) for j in M))
prior = False
for j in M:
    add(neg(G[j]),prior)
    prior = gate(prior,K[j],True)

r = dict(E)
r.update({(2,j):K[j] for j in M})
r.update({(j,28):L[j] for j in M})
r[2,28] = False
arc = {}
for (a,b),x in r.items():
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

miss = []
overlap = []
for v in T:
    for s in (0,1):
        get = lambda j: arc[(v,j) if s==0 else (j,v)]
        left = False if v not in M else get(2)
        right = False if v not in M else get(28)
        same = AND(left,right)
        if same is not False: overlap.append(same)
        t = [True]+[False]*8
        pre = {}
        for j in M:
            x = False if v==j else get(j)
            pre[j] = t
            add(neg(t[8]),neg(x))
            add(neg(t[5]),neg(x),neg(left))
            add(neg(t[6]),neg(x),neg(right))
            add(neg(t[5]),neg(x),K[j])
            add(neg(t[7]),neg(x),G[j])
            for a in range(3,j-4):
                if a==v: continue
                xa = get(a)
                add(neg(xa),pre[a][1],neg(t[5]),E[a,j],K[j])
                add(neg(xa),pre[a][1],neg(t[7]),E[a,j],G[j])
                if a<j-6:
                    add(neg(t[7]),neg(x),E[a,j],pre[a+1][1])
            t = step(t,x)
        if v in M:
            for k in range(1,9):
                miss.append(AND(neg(t[k]),neg(left) if k>=6 else True,
                                neg(right) if k>=7 else True))
        rev = [True]+[False]*6
        for j in reversed(M):
            x = False if j==v else get(j)
            add(neg(x),neg(rev[6]),L[j])
            rev = step(rev,x)

# The first four peel anchor counts sum to 90-m, where m is the
# number of missing anchors. The last three counts are |K|,|L|,|G|.
# A middle class has capacity 8, reduced to 5 if it contains 2
# and to 6 if it contains 28 (5 if both). Denoting by b the number
# containing both, exact double counting gives
#     unused capacity + 2m + |K| + 20 = 2|G| + 2b.
pm = []
for m in (2,3,4,5):
    aa = ([path(m,j,27) for j in range(3,29-m)] if m%2 else
          [path(m,3,j) for j in range(m+2,28)])
    assert len(aa)==26-m
    pm.extend(neg(x) for x in aa)
assert len(pm)==90
gl = [x for x in G.values() if x is not False]
kl = [x for x in K.values() if x is not False]
B = thresholds(overlap,15)
# Only 14 vertices can belong to K intersect L; at most one of each
# vertex's two classes can count towards b.
add(neg(B[15]))
for _ in range(1):
    xs = miss+pm+pm+kl+[-x for x in gl]*2+[-x for x in overlap]*2
    assert all(type(x) is int for x in xs)
    bound = 2*(len(gl)+len(overlap))-20
    it = ITotalizer(lits=xs,ubound=bound,top_id=nv)
    nv = it.top_id
    C.extend(it.cnf.clauses)
    add(-it.rhs[bound])
    it.delete()

def verify(model):
    pos = set(model)
    A = [[False]*29 for _ in range(29)]
    for (a,b),x in E.items(): A[a][b] = A[b][a] = x in pos
    for j in M:
        for u in (1,2):
            A[u][j] = A[j][u] = K[j] is not False and K[j] in pos
        A[j][28] = A[28][j] = L[j] is not False and L[j] in pos
    print("HEX"," ".join(format(sum(int(A[a][b])<<(b-a-1)
          for b in range(a+1,29)),"x") for a in range(1,29)),flush=True)
    red = sum(A[a][b] and A[b][c] and A[c][d] and A[a][d]
              for a,b,c,d in combinations(range(1,29),4))
    ap = [0]*3
    for a,b,c,d,e,f,g,h,i in combinations(range(1,29),9):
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

print("p=28 exact middle projection:",len(E),"free edges",nv,"vars",len(C),"clauses",
      flush=True)
dead = set()
order = [0,14,1,13,2,12,3,11,4,10,5,9,6,8,7]
with Solver(name="mcb",bootstrap_with=C) as s:
    sat = False
    for sec in (.6,2.5,9,30):
        for b in order:
            left = 248-(monotonic()-start)
            if b in dead or left<=0: continue
            ass = ([-B[1]] if b==0 else [B[b],-B[b+1]])
            tm = Timer(min(left,sec),s.interrupt)
            tm.start()
            try: ans = s.solve_limited(assumptions=ass,expect_interrupt=True)
            finally: tm.cancel(); tm.join(); s.clear_interrupt()
            if ans is True:
                print("SAT b",b,flush=True)
                verify(s.get_model()); sat=True; break
            if ans is False:
                core = s.get_core()
                if core is not None: s.add_clause([-x for x in core])
                dead.add(b)
                print("UNSAT b",b,flush=True)
        print("pass",sec,"refuted b",sorted(dead),"conflicts",
              s.accum_stats()["conflicts"],flush=True)
        if sat or len(dead)==15 or monotonic()-start>=248: break
    print("p=28 open b values",sorted(set(order)-dead),"elapsed",round(monotonic()-start,1),
          flush=True)
```
