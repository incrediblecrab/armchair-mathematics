```python
from functools import lru_cache
from collections import Counter
from itertools import combinations
from threading import Timer
from hashlib import sha256
from time import monotonic
from pysat.solvers import Solver

def bits(m):
    while m:
        i=m&-m
        yield i
        m-=i

def subs(m):
    a=m
    while a:
        yield a
        a=(a-1)&m

# Three interchangeable petals, each with a reversible pair E, two
# double-loss pairs D and four triples T. All six first moves are conjugate.
W=[1,2,4,8,48]
S=W[:4]
F=48
loss={16:{1,4},32:{2,8}}
for a in range(3):
    off=6+18*a
    E,D,H,U,V,T,R=[b<<off for b in (3,12,48,448,3584,28672,229376)]
    W += [E,D,H,U,V,T,R]
    for i,b in zip(bits(E),S[:2]):
        loss[i]={b}
    for i in bits(D):
        loss[i]={U,V}
    for i in bits(H):
        loss[i]={T,R}
    for b,t in ((U,E),(V,D),(T,H)):
        for i in bits(b):
            loss[i]={t}
    for i,b in zip(bits(R),(F,4,8)):
        loss[i]={b}
assert all(sum(b in L for L in loss.values())==5-b.bit_count() for b in W)
assert all(not(i&b) for i,L in loss.items() for b in L)
def sw(z,m):
    v=(z^(z>>1))&m
    return z^v^(v<<1)
@lru_cache(None)
def pet(z):
    p=z&229379
    for m in (12,48,448,3584,28672):
        p|=(m&-m)*((1<<(z&m).bit_count())-1)
    return p
@lru_cache(None)
def canon(z):
    a=z&63
    ps=[pet((z>>(6+18*j))&262143) for j in range(3)]
    def code(a,ps):
        return a+sum(b<<(6+18*j) for j,b in enumerate(sorted(ps)))
    return min(code(a,ps),code(sw(a,21),[sw(p,1+65536) for p in ps]))

ids={}
top=0
def new():
    global top
    top+=1
    return top
def c(z):
    z=canon(z)
    if z not in ids: ids[z]=new()
    return ids[z]
pin={}
def fix(z,b):
    h=c(z)
    assert h not in pin or pin[h]==b
    pin[h]=b
def state(z,B):
    fix(z,0)
    for b in B:
        for a in subs(b): fix(z^a,int(a==b))
        for j in range(60): c(z^b^(1<<j))
def repair(B,d,k,b):
    return [(d^k if t==d else b|k if t==b else t) for t in B]
state(0,W)
for i,L in loss.items():
    for b in W:
        if i&b: continue
        fix(i^b,int(b not in L))
        for a in subs(b):
            c(i^a)
            if b in L: fix(i^a,0)
z=64
V=repair(W,W[5],z,1)
state(z,V)
clauses=[]
@lru_cache(None)
def lossvar(hs):
    v=new()
    clauses.extend([[-v,-h] for h in hs])
    clauses.append([v,*hs])
    return v
second=[]
rows=[]
cols={b:[] for b in V}
for d in V:
    if d.bit_count()<2: continue
    for k in bits(d):
        y=z^k
        L={b:lossvar(tuple(sorted({c(y^a) for a in subs(b)})))
           for b in V if b!=d}
        for b,h in L.items(): cols[b].append(h)
        ls=list(L.values())
        clauses.append(ls)
        m=new()
        # If not multi, there is exactly one smaller target.
        for h,t in combinations(ls,2): clauses.append([m,-h,-t])
        for b,h in L.items():
            others=[t for a,t in L.items() if a!=b]
            clauses.append([-m,*others])
            if b.bit_count()>=d.bit_count(): clauses.append(others)
            elif d.bit_count()==2:
                u=new()
                clauses.extend(([-u,-m],[-u,h],[u,m,-h]))
                rep=repair(V,d,k,b)
                second.append((y,rep,u))
                for t in rep:
                    for a in subs(t):
                        v=c(y^a)
                        clauses.append([-u,v if t==a else -v])
        rows.append(m)

adj={}
for a,v in ids.items():
    ns=Counter(ids[h] for j in range(60) if (h:=canon(a^(1<<j))) in ids)
    if sum(ns.values())>5: adj[v]=ns
print("domain, explicit orbits, clauses",
      sum(1 for _ in ids),len(rows),len(clauses),flush=True)
while True:
    sz=len(pin)
    for v,ns in adj.items():
        caps=[5,5]
        for h,w in ns.items():
            if h in pin: caps[1-pin[h]]-=w
        allowed=[b for b in (0,1) if caps[b]>=0 and pin.get(v,b)==b]
        assert allowed
        if len(allowed)==1:
            b,=allowed
            pin[v]=b
            for h,w in ns.items():
                if h not in pin and w>caps[b]: pin[h]=b
    if sz==len(pin): break

# One-sided weighted threshold BDD. Output literal encodes a sufficient
# requirement that the listed costs do not exceed the budget.
cnf=[]
@lru_cache(None)
def threshold(items,cap):
    if cap<0: return False
    if sum(w for _,w in items)<=cap: return True
    (h,w),*rest=items
    lo=threshold(tuple(rest),cap)
    hi=threshold(tuple(rest),cap-w)
    r=new()
    for switch,child in ((h,lo),(-h,hi)):
        if child is True: continue
        cl=[-r,switch]
        if child is not False: cl.append(child)
        cnf.append(cl)
    return r
def bound(guard,lits,k):
    ns=Counter(lits)
    for h in list(ns):
        if abs(h) in pin:
            if pin[abs(h)]==(h>0): k-=ns[h]
            del ns[h]
    req=threshold(tuple(sorted(ns.items(),key=lambda x:(-x[1],x[0]))),k)
    if req is not True: cnf.append(guard+([] if req is False else [req]))
for v,ns in adj.items():
    for b in (0,1):
        if pin.get(v,b)!=b: continue
        bound([] if v in pin else [-v if b else v],
              [(-h if b else h) for h,w in ns.items() for _ in range(w)],5)
for b,ls in cols.items(): bound([],ls,5-b.bit_count())
bound([],rows,14)
for v,b in pin.items(): cnf.append([v if b else -v])
for cl in clauses:
    if not any(abs(h) in pin and pin[abs(h)]==(h>0) for h in cl):
        cnf.append([h for h in cl if abs(h) not in pin])
print("pinned,total vars,CNF",len(pin),top,len(cnf),flush=True)
for name in ("cadical195","glucose42","maplesat"):
    with Solver(name=name,bootstrap_with=cnf) as sol:
        start=monotonic()
        if name=="cadical195":
            sol.conf_budget(180000)
            ok=sol.solve_limited()
        else:
            timer=Timer(40,sol.interrupt)
            timer.start()
            try: ok=sol.solve_limited(expect_interrupt=True)
            finally: timer.cancel()
        print(name,ok,sol.accum_stats(),round(monotonic()-start,2),flush=True)
        if ok:
            tr={h for h in sol.get_model() if h>0}
            assert all((h in tr)==b for h,b in pin.items())
            assert all(any((abs(h) in tr)==(h>0) for h in cl) for cl in clauses)
            assert all(sum(w for h,w in ns.items() if (h in tr)!=(v in tr))<=5
                       for v,ns in adj.items())
            print("active second exchanges at representative:",sum(u in tr for _,_,u in second))
            print(sha256(b"".join(a.to_bytes(8,"little")+bytes([h in tr])
                                  for a,h in sorted(ids.items()))).hexdigest())
        if ok is not None: break
```
