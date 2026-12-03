```python
from itertools import combinations
from time import monotonic
from threading import Timer
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Solver

# Self-contained: no files or variables from earlier runs are needed.
class CNF:
    def __init__(self):
        self.ids = IDPool()
        self.cl = []
    def new(self):
        return self.ids.id()
    def card(self, lits, bound, mode, guard=()):
        lits = list(lits)
        lo, hi = 0, len(lits)
        if ((mode in ("eq", "ge") and bound > hi) or
            (mode in ("eq", "le") and bound < lo)):
            self.cl.append(list(guard))
            return
        if mode == "ge" and bound <= lo or mode == "le" and bound >= hi:
            return
        enc = {"eq": CardEnc.equals, "ge": CardEnc.atleast, "le": CardEnc.atmost}[mode]
        self.cl.extend(list(guard) + c for c in enc(
            lits=lits, bound=bound, vpool=self.ids, encoding=EncType.seqcounter).clauses)

def projection(q, s):
    F = CNF()
    B = tuple(range(6))
    R = {p:F.new() for p in combinations(B, 2)}
    def red(i,j):
        return R[min(i,j),max(i,j)]
    order = list(B)
    order.insert(s, 6)
    for a,b,c,d,e,f in combinations(order, 6):
        F.cl.append([red(i,j) for i,j in ((a,f),(b,f),(b,e),(c,e),(c,d))
                     if 6 not in (i,j)])
    for C in combinations(B, 5):
        F.cl.append([-red(i,j) for i,j in combinations(C, 2)])

    # r red edges in B. On x+B there are 21-r blue edges, at most 18.
    F.card(R.values(), 3, "ge")
    target = q-15-s
    if target < 3:
        F.cl.append([])
        return F,R
    # t_i = number of blue edges i--A = red_degree_B(i) + [i<s] + z_i.
    # Since q = e(B)+e(A,B), sum(z_i)+r = q-15-s.
    Z = [[F.new() for _ in range(target-3)] for i in B]
    for row in Z:
        F.cl.extend([a,-b] for a,b in zip(row,row[1:]))
    F.card(list(R.values())+sum(Z,[]), target, "eq")
    for k, cap in ((2,12),(3,5),(4,0)):
        for C in combinations(B,k):
            others = [j for j in B if j not in C]
            # For a red clique C, common red neighbours in A+B number at most cap.
            # Encode sum(t_i, i in C) + #non-common-red in B\C >= 18+6-k-cap.
            missing = []
            for j in others:
                w = F.new()
                xs = [-red(i,j) for i in C]
                F.cl.append([-w]+xs)
                F.cl.extend([w,-t] for t in xs)
                missing.append(w)
            # Internal edges of C contribute exactly k(k-1) to the degree sum
            # when the guard is active. All remaining degree literals are distinct.
            xs = [red(i,j) for i in C for j in others] + missing
            xs.extend(t for i in C for t in Z[i])
            F.card(xs, 18+6-k-cap-sum(i<s for i in C)-k*(k-1), "ge",
                   [-red(i,j) for i,j in combinations(C,2)])
    return F,R

def rup(clauses, proof):
    with Solver(name="m22", bootstrap_with=clauses) as ck:
        if not ck.propagate()[0]:
            return 0
        count = 0
        for line in proof:
            if line.startswith("d"):
                continue
            c = list(map(int,line.split()))
            assert c and c.pop()==0
            assert not ck.propagate(assumptions=[-t for t in c])[0], ("non-RUP",count)
            count += 1
            if not c:
                return count
            ck.add_clause(c)
        assert not ck.propagate()[0], "no checked contradiction"
        return count

def test(F, R, seconds=4):
    with Solver(name="g4", bootstrap_with=F.cl, with_proof=True) as sol:
        sol.conf_budget(6000)
        timer=Timer(seconds,sol.interrupt)
        timer.start()
        try:
            ans=sol.solve_limited(expect_interrupt=True)
        finally:
            timer.cancel()
            timer.join()
        if ans is None:
            return "UNKNOWN"
        if not ans:
            return ("RUP",rup(F.cl,sol.get_proof()))
        model = set(sol.get_model())
        return ("relaxed-SAT, e(B)",15-sum(t in model for t in R.values()))

start=monotonic()
for q in (26,25,24,23):
    branches=[(budget,budget-6-q) for budget in (90,89)
              if 58<=budget-6-q<=budget-29]
    print("q =",q,"(budget,e(A)) =",branches,flush=True)
    for s in range(6,-1,-1):
        F,R=projection(q,s)
        print("  s =",s,test(F,R),flush=True)
print("elapsed",round(monotonic()-start,1),flush=True)
```
