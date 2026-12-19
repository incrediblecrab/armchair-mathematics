```python
from itertools import combinations
from functools import lru_cache
from threading import Timer
from time import monotonic
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Solver

# Project the global pointer budget onto EVERY intermediate induced subgraph
# A+S and A+S+x, not just onto A, B+x, and the full 25 vertices.
# In addition, try the complement of the event that some red pair of B
# has at least 12 common red neighbours in A.
class Form:
    def __init__(self):
        self.ids=IDPool()
        self.cl=[]
    def new(self):
        return self.ids.id()
    def card(self,xs,k,mode,guard=()):
        xs=list(xs)
        if mode=="le":
            return self.card([-x for x in xs],len(xs)-k,"ge",guard)
        if k<=0: return
        if k>len(xs):
            self.cl.append(list(guard))
            return
        if k==1:
            self.cl.append(list(guard)+xs)
            return
        if k==len(xs):
            self.cl.extend(list(guard)+[x] for x in xs)
            return
        cs=CardEnc.atleast(xs,bound=k,vpool=self.ids,encoding=EncType.seqcounter).clauses
        self.cl.extend(list(guard)+c for c in cs)
    def eq(self,xs,k):
        xs=list(xs)
        self.card(xs,k,"ge")
        self.card(xs,k,"le")

def build(budget,a,s,no12=False):
    F=Form()
    V=tuple(range(6))
    P=tuple(combinations(V,2))
    R={p:F.new() for p in P}
    def red(i,j): return R[min(i,j),max(i,j)]
    order=list(V)
    order.insert(s,6)
    for u,b,c,d,e,f in combinations(order,6):
        F.cl.append([red(i,j) for i,j in ((u,f),(b,f),(b,e),(c,e),(c,d))
                     if 6 not in (i,j)])
    for C in combinations(V,5):
        F.cl.append([-red(i,j) for i,j in combinations(C,2)])
    q=budget-6-a
    target=q-15-s
    F.card(R.values(),3,"ge")
    if target<3:
        F.cl.append([])
        return F,R
    Z=[[F.new() for _ in range(target-3)] for i in V]
    for row in Z:
        F.cl.extend([u,-v] for u,v in zip(row,row[1:]))
    F.eq(list(R.values())+sum(Z,[]),target)
    for k in range(1,7):
        for S in combinations(V,k):
            U=set(S)
            outside=[i for i in V if i not in U]
            earlier=sum(i<s for i in S)
            z=[t for i in S for t in Z[i]]
            # sum(t_i:i in S) + e_blue(S)
            # = binom(k,2) + #red B-edges incident to S + earlier + sum(z_i:i in S).
            # Adding x contributes k edges for a budget increase of only 4.
            xs=[R[p] for p in P if p[0] in U or p[1] in U]+z
            F.card(xs,62-a+4*k-max(0,k-4)-k*(k-1)//2-earlier,"le")
            if k not in (2,3,4): continue
            guard=[-red(i,j) for i,j in combinations(S,2)]
            cap={2:12,3:5,4:0}[k]
            miss=[]
            for j in outside:
                w=F.new()
                ls=[-red(i,j) for i in S]
                F.cl.append([-w]+ls)
                F.cl.extend([w,-v] for v in ls)
                miss.append(w)
            ts=[red(i,j) for i in S for j in outside]+z
            fixed=k*(k-1)+earlier
            F.card(ts+miss,18+6-k-cap-fixed,"ge",guard)
            if no12 and k==2:
                # If i,j red and t_i+t_j<=6, at least 12 of A are
                # common red neighbours, forming a red-triangle-free 12-set.
                F.card(ts,7-fixed,"ge",guard)
    return F,R

def rup(cs,proof):
    with Solver(name="m22",bootstrap_with=cs) as ck:
        if not ck.propagate()[0]: return 0
        count=0
        for line in proof:
            if line.startswith("d"): continue
            clause=list(map(int,line.split()))
            assert clause.pop()==0
            assert not ck.propagate(assumptions=[-u for u in clause])[0],("not RUP",count)
            count+=1
            if not clause: return count
            ck.add_clause(clause)
        assert not ck.propagate()[0]
        return count

def test(b,a,s,flag):
    F,R=build(b,a,s,flag)
    with Solver(name="g4",bootstrap_with=F.cl,with_proof=True) as sol:
        sol.conf_budget(18000)
        timer=Timer(3,sol.interrupt)
        timer.start()
        try: ans=sol.solve_limited(expect_interrupt=True)
        finally: timer.cancel();timer.join()
        if ans is None: return "?"
        if ans is False: return "U"+str(rup(F.cl,sol.get_proof()))
        model=set(sol.get_model())
        return "S"+str(15-sum(r in model for r in R.values()))

start=monotonic()
print("U = checked UNSAT (RUP steps), S = projection SAT (e(B)), ? = UNKNOWN",flush=True)
for b in (90,89):
    for a in range(b-29,57,-1):
        outcomes=[]
        for s in range(7):
            base=test(b,a,s,False)
            forbid=test(b,a,s,True) if base.startswith("S") else "-"
            outcomes.append((s,base,forbid))
        print("budget,e(A), (s,base,forbid forced 12-set):",b,a,outcomes,flush=True)
print("elapsed",round(monotonic()-start,1))
```
