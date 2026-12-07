```python
from itertools import combinations, combinations_with_replacement, permutations
from collections import Counter
from threading import Timer
from pysat.solvers import Solver
from pysat.card import CardEnc
from pysat.formula import IDPool

def certify(base, seconds):
    with Solver(name="g4",bootstrap_with=base,with_proof=True) as s:
        clock=Timer(seconds,s.interrupt)
        clock.start()
        try:
            ans=s.solve_limited(expect_interrupt=True)
        finally:
            clock.cancel()
            clock.join()
        if ans is None: return "UNKNOWN",s.accum_stats()["conflicts"]
        if ans: return "SAT",set(i for i in s.get_model() if i>0)
        proof=s.get_proof()
    with Solver(name="m22",bootstrap_with=base) as check:
        n=0
        for line in proof:
            if line.startswith("d"): continue
            q=list(map(int,line.split()))
            assert q.pop()==0
            assert not check.propagate(assumptions=[-u for u in q])[0]
            check.add_clause(q)
            n+=1
        assert not check.propagate()[0]
    return "RUP-UNSAT",n

# At 212 the five checked 12-side leaves from turn 3 give h<=2 for
# every regular red pair, since its common red side has size 9+h.
# In an all-regular triangle-free 11-side every internal red edge xy
# has 11-d(x)-d(y) internal common blue neighbours. Thus d(x)+d(y)>=9.
# Local degrees are at most 5 and at least 17-(25-11)=3. In particular
# every vertex has a red neighbour, so every degree is at least 4.
P=list(combinations(range(11),2))
p=IDPool()
E={q:p.id() for q in P}
base=[[-E[a,b],-E[a,c],-E[b,c]] for a,b,c in combinations(range(11),3)]
base.extend([E[a,f],E[b,f],E[b,e],E[c,e],E[c,d]] for a,b,c,d,e,f in combinations(range(11),6))
heavy=[]
for a in range(11):
    D=[E[q] for q in P if a in q]
    base+=CardEnc.atleast(D,bound=4,vpool=p).clauses
    base+=CardEnc.atmost(D,bound=5,vpool=p).clauses
    t=p.id()
    heavy.append(t)
    base.extend([-t,*c] for c in CardEnc.atleast(D,bound=5,vpool=p).clauses)
for a,b in P: base.append([-E[a,b],heavy[a],heavy[b]])
ans,data=certify(base,40)
print("every common red 11-side contains the unique irregular vertex:",ans,data if ans!="SAT" else "unexpected model",flush=True)
assert ans=="RUP-UNSAT"

bits=(1,2,4,8)
maps=[tuple(sum(p[i] for i in range(4) if m&(1<<i)) for m in range(16)) for p in permutations(bits)]
orbit=set()
for t in (5,6,7):
    for D in combinations_with_replacement([m for m in range(1,16) if m.bit_count()>1],t):
        if sum(m.bit_count()-1 for m in D)!=7: continue
        s=tuple(7-sum(bool(m&b) for m in D) for b in bits)
        if min(s)<0 or max(s)>4 or sum(s)+t!=21: continue
        seq=D+tuple(b for b,c in zip(bits,s) for _ in range(c))
        orbit.add((tuple(sorted(s,reverse=True)),min(tuple(sorted(p[m] for m in seq)) for p in maps)))
Ts=sorted(orbit,key=lambda v:(tuple(-i for i in v[0]),v[1]))
leaves=[]
counts=Counter()
for i,(_,seq) in enumerate(Ts):
    for mark in sorted(set(m for m in seq if m.bit_count()>=2)):
        counts["nonsingleton marks before caps"]+=1
        hh={a|b:sum(m&(a|b)==a|b for m in seq) for a,b in combinations(bits,2)}
        if max(hh.values())>2: continue
        counts["after cap 2"]+=1
        if any(mark & pair for pair,h in hh.items() if h==2): continue
        leaves.append((i,mark))
print("212 coverage, counting marked mask values without stabilizer pruning:",dict(counts),"survivors",leaves,flush=True)

# Structural names here are NOT positions. No order is presumed: omit
# order constraints on the 25 vertices, using only necessary consequences.
def make(seq,mark):
    p=IDPool()
    V=range(25)
    P=list(combinations(V,2))
    v=4+seq.index(mark)
    E={}
    for a,b in P:
        if b<4: E[a,b]=True
        elif a<4: E[a,b]=not bool((1<<a)&seq[b-4])
        elif seq[a-4]==seq[b-4] and seq[a-4].bit_count()==1: E[a,b]=False
        else: E[a,b]=p.id()
    def e(a,b): return E[min(a,b),max(a,b)]
    def neg(t): return not t if type(t) is bool else -t
    base=[]
    def cl(c):
        q=[]
        for t in c:
            if t is True: return
            if t is not False: q.append(t)
        base.append(q)
    def card(q,k,atleast=False,guard=()):
        if any(t is True for t in guard): return
        q=list(q)
        k-=sum(t is True for t in q)
        q=[t for t in q if type(t) is not bool]
        if (k<=0 if atleast else k>=len(q)): return
        if (k>len(q) if atleast else k<0): cl(guard); return
        for c in (CardEnc.atleast if atleast else CardEnc.atmost)(q,bound=k,vpool=p).clauses: cl([*guard,*c])
    def both(u,w):
        if u is False or w is False: return False
        if u is True: return w
        if w is True: return u
        t=p.id()
        base.extend([[-t,u],[-t,w],[t,-u,-w]])
        return t
    for a in V:
        q=[e(a,b) for b in V if b!=a]
        card(q,17-(a==v))
        card(q,17-(a==v),True)
    for a,b in P:
        if v in (a,b) or e(a,b) is False: continue
        h=[both(neg(e(a,c)),neg(e(b,c))) for c in V if c not in (a,b)]
        guard=[neg(e(a,b))]
        card(h,2,guard=guard)
        # If h=2, the unique irregular vertex belongs to the 11-side,
        # i.e. it must be RED to both endpoints of the pair.
        for x in (a,b): card(h,1,guard=guard+[e(x,v)])
    for k,isred in ((5,True),(6,False)):
        for S in combinations(V,k):
            cl(neg(E[q]) if isred else E[q] for q in combinations(S,2))
    return base,E

for i,m in leaves:
    base,E=make(Ts[i][1],m)
    ans,data=certify(base,65)
    if ans=="SAT":
        mask=sum(1<<j for j,t in enumerate(E.values()) if (t if type(t) is bool else t in data))
        data="unordered relaxation "+hex(mask)
    print("212 leaf",i,m,ans,data,flush=True)
```
