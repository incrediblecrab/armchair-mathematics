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

def new():
    global nv
    nv += 1
    return nv

def neg(x):
    return not x if type(x) is bool else -x

def add(*xs):
    if not any(x is True for x in xs):
        C.append([x for x in xs if x is not False])

def both(x,y):
    if x is False or y is False: return False
    if x is True: return y
    if y is True: return x
    z = new()
    add(-z,x); add(-z,y); add(z,neg(x),neg(y))
    return z

def gate(old,x,y):
    if old is True or x is False or y is False: return old
    if old is False: return both(x,y)
    z = new()
    add(neg(old),z); add(neg(x),neg(y),z)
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
    if m>=3: add(neg(z),path(m-2,a,b))
    return z

h = {j:path(6,3,j) for j in S}
g = {j:path(8,3,j) for j in S}
H,G = thresh(h.values(),14),thresh(g.values(),13)
for a,b in E: add(E[a,b],neg(path(8,a+1,b)))
for a,b,c,d in combinations(S,4):
    add(-E[a,b],-E[b,c],-E[c,d],-E[a,d])
side = {a:new() for a in S}
for a,b in E:
    add(-E[a,b],neg(h[b]),side[a])
    add(-E[a,b],neg(h[a]),-side[b])
for a,b,c in combinations(S,3):
    add(neg(h[a]),-E[a,b],-E[b,c],neg(h[c]))

# p=none canonical frame, with minimal rather than identical rows.
r = dict(E)
for j in S: r[1,j],r[2,j] = g[j],h[j]
r[1,2] = False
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
        yz = r[min(y,z),max(y,z)]
        add(*nt,arc[x,y])
        add(neg(arc[x,y]),neg(arc[x,z]),neg(yz))
        add(neg(arc[y,x]),neg(arc[z,x]),neg(yz))

miss = [[],[]]
for v in T:
    for s in (0,1,2):
        if s==2 and v==2: continue
        def get(j):
            if j==v: return False
            if s==0: return arc[v,j]
            if s==1: return arc[j,v]
            return arc[j,v] if j>v else arc[v,j]
        left = False if v==2 else (get(2) if s<2 else h[v])
        t = [True]+[False]*8
        pre = {}
        for j in S:
            x = get(j)
            pre[j] = t
            add(neg(t[8]),neg(x))
            add(neg(left),neg(t[5]),neg(x))
            add(neg(t[5]),neg(x),h[j])
            add(neg(t[7]),neg(x),g[j])
            if s<2:
                for a in range(3,j-4):
                    if a==v: continue
                    add(neg(get(a)),pre[a][1],neg(t[5]),E[a,j],h[j])
                    add(neg(get(a)),pre[a][1],neg(t[7]),E[a,j],g[j])
                    if a<j-6:
                        add(neg(t[7]),neg(x),E[a,j],pre[a+1][1])
            t = step(t,x)
        if v!=2 and s<2:
            for k in range(1,9):
                miss[s].append(neg(t[k]) if k<=5 else both(neg(left),neg(t[k])))

pm = []
for m in (2,3,4,5,7):
    ls = ([path(m,j,28) for j in range(3,30-m)] if m%2 else
          [path(m,3,j) for j in range(m+2,29)])
    pm.extend(map(neg,ls))
assert len(pm)==114
om = []
layer = {ab:neg(x) for ab,x in r.items()}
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
        om.append(neg(seen))
    layer = nxt
for x in layer.values(): add(neg(x))
MM,OO = total(pm,2),total(om,3)
FF = [total(xs,4) for xs in miss]
short = thresh((arc[j,2] for j in S),9)
first = {}
prior = False
for j in S:
    add(neg(g[j]),prior)
    first[j] = both(h[j],neg(prior))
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
    hm = {}
    for m in (6,8):
        hm[m] = set()
        for u in combinations(S,m):
            w = [u[-1-k//2] if k%2==0 else u[k//2] for k in range(m)]
            if all(not A[x][y] for x,y in zip(w,w[1:])): hm[m].add(u[-1])
    print("MC4",red,"/",comb(28,4),"AP9",ap,"/",comb(28,9),
          "H6/H8",sorted(hm[6]),sorted(hm[8]),flush=True)
    assert red==sum(ap)==0 and all(A[2][j] for j in hm[6])

def certify(d,limit):
    n0 = len(C)
    add(H[d]); add(-H[d+1])
    add(-G[d]); add(G[(d+7)//2])
    for j in S: add(-G[d-1],neg(h[j]),first[j],g[j])
    selectors = []
    cases = []
    for t in range((d+7)//2,d):
        for m in range(1+(2*t-d-6)//2):
            # This one cell already has a standalone checked refutation.
            if (d,t,m)==(13,12,0): continue
            for b in range(d-8,9):
                f0 = d+t-3-3*b-m
                f1 = d+t-3-3*(d-b)-m
                if min(f0,f1)<0: continue
                assert f0+f1==2*t-d-6-2*m
                q = new()
                selectors.append(q)
                cases.append((t,m,b,f0,f1))
                for x in (G[t],-G[t+1],short[b],neg(short[b+1]),
                          MM(m),OO(m+1),FF[0](f0),FF[1](f1)):
                    add(-q,x)
                if m==0:
                    for x in pm: add(-q,neg(x))
                for s,f in enumerate((f0,f1)):
                    if f==0:
                        for x in miss[s]: add(-q,neg(x))
    add(*selectors)
    dg = sha256(f"p cnf {nv} {len(C)}\n".encode())
    for cl in C: dg.update((" ".join(map(str,cl))+" 0\n").encode())
    print("d",d,"cases (t,m,b,Fout,Fin)",cases,"CNF",nv,len(C),dg.hexdigest(),flush=True)
    try:
        with Solver(name="mcb",bootstrap_with=C,with_proof=True) as s:
            tm = Timer(limit,s.interrupt)
            tm.start()
            try: ans = s.solve_limited(expect_interrupt=True)
            finally: tm.cancel(); tm.join(); s.clear_interrupt()
            print("d",d,"result",ans,"conflicts",s.accum_stats()["conflicts"],
                  "elapsed",round(monotonic()-start,1),flush=True)
            if ans is True: verify(s.get_model())
            if ans is not False: return ans
            proof = s.get_proof()
        dig = sha256()
        reached = False
        count = 0
        with Solver(name="g4",bootstrap_with=C) as chk:
            for line in proof:
                dig.update((line+"\n").encode())
                if line.startswith("d "): continue
                cl = list(map(int,line.split()))
                assert cl.pop()==0
                ok,_ = chk.propagate(assumptions=[-x for x in cl])
                assert not ok, ("non-RUP addition",count+1)
                chk.add_clause(cl)
                count += 1
                if not cl: reached=True; break
                if count%2048==0 and monotonic()-start>279: break
        print("d",d,"RUP additions",count,"empty",reached,
              "checked prefix SHA256",dig.hexdigest(),"elapsed",
              round(monotonic()-start,1),flush=True)
        return False
    finally:
        del C[n0:]

if certify(13,100) is not True:
    left = 265-(monotonic()-start)
    if left>40: certify(12,min(78,left-12))
```
