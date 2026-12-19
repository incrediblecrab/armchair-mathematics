```python
from itertools import combinations
from functools import cache
from hashlib import sha256
from threading import Timer
from time import monotonic
from math import comb
from pysat.card import ITotalizer
from pysat.solvers import Solver

start = monotonic()
S = range(3,29)
T = range(2,29)
E = {ab:i+1 for i,ab in enumerate(combinations(S,2))}
C = []
nv = len(E)

def fresh():
    global nv
    nv += 1
    return nv

def no(x):
    return not x if type(x) is bool else -x

def add(*xs):
    if not any(x is True for x in xs):
        C.append([x for x in xs if x is not False])

def conj(x,y):
    if x is False or y is False: return False
    if x is True: return y
    if y is True: return x
    z = fresh()
    add(-z,x); add(-z,y); add(z,no(x),no(y))
    return z

def gate(old,x,y):
    if old is True or x is False or y is False: return old
    if old is False: return conj(x,y)
    z = fresh()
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
    off = sum(x is True for x in xs)
    ls = [x for x in xs if type(x) is int]
    it = ITotalizer(lits=ls,ubound=cap,top_id=nv)
    nv = it.top_id
    C.extend(it.cnf.clauses)
    rhs = list(it.rhs)
    it.delete()
    return lambda b: False if b<off else -rhs[b-off]

@cache
def path(m,a,b):
    if b-a+1<m: return False
    if m==1: return True
    if m%2: old,inner = path(m,a,b-1),path(m-1,a+1,b)
    else: old,inner = path(m,a+1,b),path(m-1,a,b-1)
    z = gate(old,-E[a,b],inner)
    if m>=3: add(no(z),path(m-2,a,b))
    return z

h = {j:path(6,3,j) for j in S}
g = {j:path(8,3,j) for j in S}
H,G = thresh(h.values(),17),thresh(g.values(),17)
for a,b in E: add(E[a,b],no(path(8,a+1,b)))
for a,b,c,d in combinations(S,4):
    add(-E[a,b],-E[b,c],-E[c,d],-E[a,d])
Dside = {a:fresh() for a in S}
for a,b in E:
    add(-E[a,b],no(h[b]),Dside[a])
    add(-E[a,b],no(h[a]),-Dside[b])
for a,b,c in combinations(S,3):
    add(no(h[a]),-E[a,b],-E[b,c],no(h[c]))

# Minimal none frame. The full graph uses different rows; the
# orientation only needs vertex 2 and the unrestricted suffix.
r = dict(E)
for j in S: r[1,j],r[2,j] = g[j],h[j]
r[1,2] = False
arc = {}
for (a,b),x in r.items():
    if a==1: continue
    if x is False:
        arc[a,b] = arc[b,a] = False
        continue
    f,v = arc[a,b],arc[b,a] = fresh(),fresh()
    add(-f,x); add(-v,x); add(-f,-v); add(no(x),f,v)
for a,b,c in combinations(T,3):
    nt = (no(r[a,b]),no(r[b,c]),no(r[a,c]))
    for x,y,z in ((a,b,c),(b,c,a),(c,a,b)):
        yz = r[min(y,z),max(y,z)]
        add(*nt,arc[x,y])
        add(no(arc[x,y]),no(arc[x,z]),no(yz))
        add(no(arc[y,x]),no(arc[z,x]),no(yz))

miss = [[],[]]
for v in T:
    for s in (0,1,2):
        if s==2 and v==2: continue
        def get(j):
            if j==v: return False
            if s==0: return arc[v,j]
            if s==1: return arc[j,v]
            # In cyclic order after v, incoming neighbours before
            # the cut at 2 plus outgoing after it form a blue clique.
            return arc[j,v] if j>v else arc[v,j]
        left = False if v==2 else (get(2) if s<2 else h[v])
        t = [True]+[False]*8
        pre = {}
        for j in S:
            x = get(j)
            pre[j] = t
            add(no(t[8]),no(x))
            add(no(t[5]),no(x),no(left))
            add(no(t[5]),no(x),h[j])
            add(no(t[7]),no(x),g[j])
            if s<2:
                for a in range(3,j-4):
                    if a==v: continue
                    add(no(get(a)),pre[a][1],no(t[5]),E[a,j],h[j])
                    add(no(get(a)),pre[a][1],no(t[7]),E[a,j],g[j])
                    if a<j-6:
                        add(no(t[7]),no(x),E[a,j],pre[a+1][1])
            t = step(t,x)
        if v!=2 and s<2:
            for k in range(1,9):
                miss[s].append(no(t[k]) if k<=5 else conj(no(left),no(t[k])))

pm = []
for m in (2,3,4,5,7):
    ls = ([path(m,j,28) for j in range(3,30-m)] if m%2 else
          [path(m,3,j) for j in range(m+2,29)])
    pm.extend(map(no,ls))
assert len(pm)==114
om = []
layer = {ab:no(x) for ab,x in r.items()}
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
            nxt[ab] = conj(x,seen)
            seen = gate(seen,x,True)
        om.append(no(seen))
    layer = nxt
for x in layer.values(): add(no(x))
M,O = total(pm,5),total(om,6)
F = [total(xs,10) for xs in miss]
joint = total(miss[0]+miss[1]+pm+pm,10)
short = [thresh((arc[j,2] if s==0 else arc[2,j] for j in S),9) for s in (0,1)]
prior = False
first = {}
for j in S:
    add(no(g[j]),prior)
    first[j] = conj(h[j],no(prior))
    prior = gate(prior,h[j],True)

def verify(model):
    pos = set(model)
    A = [[False]*29 for _ in range(29)]
    for (a,b),x in r.items():
        A[a][b] = A[b][a] = x is not False and x in pos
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
    assert red==sum(ap)==0 and all(A[2][j] for j in Hm[6])

def solve_d(d,sec):
    common = len(C)
    add(H[d]); add(-H[d+1]); add(-G[d]); add(G[(d+7)//2])
    for j in S: add(-G[d-1],no(h[j]),first[j],g[j])
    # Choose the exact number t of H8, inward misses m, and short
    # outgoing classes b. Each combination fixes BOTH directional
    # deficits, so negative-capacity cases need no SAT subproblem.
    selectors = []
    for t in range((d+7)//2,d):
        f = 2*t-d-6
        add(-G[t],G[t+1],joint(f))
        for m in range(f//2+1):
            for b in range(max(0,d-8),min(d,8)+1):
                f0 = d+t-3-3*b-m
                f1 = d+t-3-3*(d-b)-m
                if min(f0,f1)<0: continue
                assert f0+f1==f-2*m
                v = fresh()
                selectors.append(v)
                for x in (G[t],-G[t+1],M(m),O(m+1),F[0](f0),F[1](f1),
                          short[0][b],no(short[0][b+1]),short[1][d-b],
                          no(short[1][d-b+1])):
                    add(-v,x)
    add(*selectors)
    dg = sha256(f"p cnf {nv} {len(C)}\n".encode())
    for cl in C: dg.update((" ".join(map(str,cl))+" 0\n").encode())
    print("d",d,"cases",len(selectors),"cnf",nv,len(C),dg.hexdigest(),flush=True)
    with Solver(name="mcb",bootstrap_with=C,with_proof=True) as s:
        tm = Timer(sec,s.interrupt)
        tm.start()
        try: ans = s.solve_limited(expect_interrupt=True)
        finally: tm.cancel(); tm.join(); s.clear_interrupt()
        print("d",d,"result",ans,"conflicts",s.accum_stats()["conflicts"],
              "elapsed",round(monotonic()-start,1),flush=True)
        if ans is True: verify(s.get_model())
        proof = s.get_proof() if ans is False else []
    if proof:
        dg = sha256()
        reached = False
        count = 0
        with Solver(name="g4",bootstrap_with=C) as chk:
            for line in proof:
                dg.update((line+"\n").encode())
                if line.startswith("d "): continue
                xs = list(map(int,line.split()))
                assert xs.pop()==0
                ok,_ = chk.propagate(assumptions=[-x for x in xs])
                assert not ok, ("non-RUP",count,line)
                chk.add_clause(xs)
                count += 1
                if not xs: reached=True; break
                if count%2048==0 and monotonic()-start>273: break
        print("d",d,"checked additions",count,"empty",reached,
              "checked prefix SHA256",dg.hexdigest(),"elapsed",round(monotonic()-start,1),
              flush=True)
    del C[common:]
    return ans

for d,sec in ((11,66),(14,77),(12,55)):
    left = 254-(monotonic()-start)
    if left<14: break
    if solve_d(d,min(sec,left)) is True: break
```
